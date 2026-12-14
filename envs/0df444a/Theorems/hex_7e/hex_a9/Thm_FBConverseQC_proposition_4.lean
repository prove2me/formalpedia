-- Prove2me | Theorems.hex_7e.hex_a9.Thm_FBConverseQC_proposition_4
-- name    : FBConverseQC.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:01.23264+00:00
-- url     : https://prove2.me/theorems/7ea995d4-76b0-5523-85f8-cd55b627005a
-- title:
--   Proposition 4 (Data processing inequality): $D^\Omega_\epsilon(\mathcal N\tau^{(0)}\|\mathcal N\tau^{(1)})\le D^\Omega_\epsilon(\tau^{(0)}\|\tau^{(1)})$ for $\Omega$ closed under composition
-- statement:
--   Let $\Omega$ be a class of bipartite operations closed under composition and $\mathcal N_{A'B'|AB}\in\mathrm{ops}^\Omega(A{:}B\to A'{:}B')$. For all states $\tau^{(0)}_{AB},\tau^{(1)}_{AB}$ and $\epsilon\in[0,1]$,
--   $$\beta^\Omega_\epsilon(\tau^{(0)}\|\tau^{(1)})\le\beta^\Omega_\epsilon(\mathcal N\tau^{(0)}\|\mathcal N\tau^{(1)}),$$
--   i.e. $D^\Omega_\epsilon(\mathcal N\tau^{(0)}\|\mathcal N\tau^{(1)})\le D^\Omega_\epsilon(\tau^{(0)}\|\tau^{(1)})$ (23).
--
--   Differences from the source:
--   - encoding: D^Ω_ϵ(Nτ0‖Nτ1) ≤ D^Ω_ϵ(τ0‖τ1) (23) → the equivalent statement about β = 2^{−D} (resp. β = 2^{−I}); reason: −log is strictly decreasing on (0,1] and −log 0 = +∞; the β form is equivalent and avoids the junk value Real.logb 2 0 = 0
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
--   - encoding: β^Ω_ϵ (Definition 3), an infimum that is +∞ when no measurement operation of Ω exists → an EReal-valued infimum; reason: Lean convention; a real infimum would give the junk value 0 on an empty set; same values on every instance of the paper
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Proposition 4 (Data processing inequality), p. 3

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Proposition 4 (Data processing inequality), p. 3, Eq. (23): if `Ω` is closed
under composition, then for any operation `N ∈ ops^Ω(A:B → A′:B′)`,
`D^Ω_ϵ(N τ(0) ‖ N τ(1)) ≤ D^Ω_ϵ(τ(0) ‖ τ(1))`; stated at the `β` level
(`D = −log β` is antitone): `β^Ω_ϵ(τ(0)‖τ(1)) ≤ β^Ω_ϵ(N τ(0)‖N τ(1))`. -/
theorem proposition_4 {x y x' y' : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    [Fintype x'] [DecidableEq x'] [Fintype y'] [DecidableEq y']
    (Ω : OpClass) (hΩ : ClosedUnderComp Ω) (N : QMap (x × y) (x' × y')) (hN : IsOp Ω N)
    (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ) (hϵ1 : ϵ ≤ 1) (τ0 τ1 : Matrix (x × y) (x × y) ℂ)
    (h0 : IsState τ0) (h1 : IsState τ1) :
    betaOmega Ω ϵ τ0 τ1 ≤ betaOmega Ω ϵ (N τ0) (N τ1) := by sorry

end FBConverseQC
