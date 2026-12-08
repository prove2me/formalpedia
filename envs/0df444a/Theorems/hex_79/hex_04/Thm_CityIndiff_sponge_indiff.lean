-- Prove2me | Theorems.hex_79.hex_04.Thm_CityIndiff_sponge_indiff
-- name    : CityIndiff.sponge_indiff
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:51.511377+00:00
-- url     : https://prove2.me/theorems/79042cdf-28df-5a97-8763-e100e05365da
-- title:
--   The sponge is indifferentiable from a random oracle
-- statement:
--   For a finite additive group $A$ (rate part), a finite $C_p$ with a designated $0$ (capacity part), a finite $M$, and an injective padding $\mathrm{pad}:M\to A^*$ with nonempty values, the simulator `spongeSim pad` makes at most one random-oracle query per invocation, and every distinguisher making $N$ primitive calls in total (a construction query $m$ counts $|\mathrm{pad}(m)|$) satisfies
--   $$\mathrm{Adv}^{\mathrm{indiff}}_{\mathrm{sponge},\mathrm{spongeSim}}(D)\le\frac{N(N+1)}{|C_p|}.$$
--
--   The constant is this mission's choice: CDMP05 states only $\varepsilon=2^{-n}\ell^2O(q^2)$ (Theorem 3.1) / $2^{-s}\ell^2O(q^2)$ (Theorem 3.3), and BDPV08 gives $N(N+1)/2^{c+1}$.
-- source:
--   G. Bertoni, J. Daemen, M. Peeters, G. Van Assche, On the indifferentiability of the sponge construction, EUROCRYPT 2008, https://doi.org/10.1007/978-3-540-78967-3_11 (main theorem; bound $N(N+1)/2^{c+1}$, taken here with constant $1$ instead of $1/2$)

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

open CityIndiff

/-- **The sponge is indifferentiable from a random oracle (BDPV08).** With a random
function on states `A × Cp` (rate part `A`, capacity part `Cp`), one output block, and
any injective padding with nonempty paddings, the fixed simulator `spongeSim pad` makes at
most one random-oracle query per invocation, and every distinguisher making `N` primitive
calls in total (construction query `m` counts `|pad m|`) has advantage at most
`N(N+1)/|Cp|`. -/
theorem CityIndiff.sponge_indiff {A Cp M : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Zero Cp] [Fintype Cp] [DecidableEq Cp] [Fintype M] [DecidableEq M]
    (pad : M → List A) (hinj : Function.Injective pad) (hne : ∀ m, pad m ≠ []) :
    (∀ ρ log s, ((spongeSim (Cp := Cp) pad).step ρ log s).depthLE 1) ∧
    ∀ (N : ℕ) (D : Dist (A × Cp) (A × Cp) M A), D.costLE (spongeCost pad) N →
      advIndiff (sponge pad) (spongeSim pad) D ≤ (N * (N + 1) : ℝ) / Fintype.card Cp := by sorry
