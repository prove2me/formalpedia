-- Prove2me | Theorems.hex_7a.hex_1e.Thm_CityIndiff_sponge_hybrid
-- name    : CityIndiff.sponge_hybrid
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:51.293217+00:00
-- url     : https://prove2.me/theorems/7a1e4b52-42df-5611-892a-355259cb54c9
-- title:
--   The sponge simulator is perfect in the hybrid world
-- statement:
--   For a finite additive group $A$, a finite $C_p$ with a designated $0$, a finite $M$, every padding $\mathrm{pad}:M\to A^*$ and every distinguisher $D$,
--   $$\Pr_f\big[D^{\mathrm{sponge}^f,\,f}=1\big]=\Pr_{F,\rho}\big[D^{\mathrm{sponge}^{S^F},\,S^F}=1\big]$$
--   with $S=$ `spongeSim pad`.
-- source:
--   G. Bertoni, J. Daemen, M. Peeters, G. Van Assche, On the indifferentiability of the sponge construction, EUROCRYPT 2008, https://doi.org/10.1007/978-3-540-78967-3_11 (the simulator of the indifferentiability proof)

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

open CityIndiff

/-- **The sponge simulator is perfect in the hybrid world.** For every padding and every
distinguisher, the real world `(sponge^f, f)` and the hybrid world
`(sponge^{S^F}, S^F)` with `S = spongeSim pad` give exactly the same output probability. -/
theorem CityIndiff.sponge_hybrid {A Cp M : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Zero Cp] [Fintype Cp] [DecidableEq Cp] [Fintype M] [DecidableEq M]
    (pad : M → List A) (D : Dist (A × Cp) (A × Cp) M A) :
    prob (fun f : A × Cp → A × Cp => realOut (sponge pad) D f = true) =
      prob (fun p : (M → A) × (spongeSim (Cp := Cp) pad).Ω =>
        hybOut (sponge pad) (spongeSim pad) D p.1 p.2 = true) := by sorry
