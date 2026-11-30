-- Prove2me | Theorems.hex_80.hex_80.Thm_Nikodym_Scaffold_digit_eq_of_trace_eq_zero
-- name    : Nikodym.Scaffold.digit_eq_of_trace_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:35.807445+00:00
-- url     : https://prove2.me/theorems/80800958-6588-5014-9483-795e3d643282
-- title:
--   Scaffold: digit eq of trace eq zero
-- statement:
--   Blueprint T01c (decoding step): if `w, w' ∈ digitSpace` have the same color and
--   `trace (wᵢ (yᵢ(w') - yᵢ(w))) = 0`, then `wᵢ = w'ᵢ`. This is D02 with `Q = Dᵢ`, `u = y_{i-1}(w)`,
--   `u' = y_{i-1}(w')`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L443-L480
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L443-L480

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}

theorem Nikodym.Scaffold.digit_eq_of_trace_eq_zero (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    {w w' : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (hw' : w' ∈ digitSpace S n q k ρ)
    (hc : color σ n q k w = color σ n q k w') (i : Fin k)
    (ht : trace σ (w i * (prefixSum n q k w' i - prefixSum n q k w i)) = 0) : w i = w' i := by sorry
