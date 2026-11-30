-- Prove2me | Theorems.hex_bf.hex_ec.Thm_Nikodym_LowerBound_ker_omittedJetsLinearMap_ne_bot
-- name    : Nikodym.LowerBound.ker_omittedJetsLinearMap_ne_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:54.799602+00:00
-- url     : https://prove2.me/theorems/bfec92e9-aa9b-477c-9d41-af1dd83a43d2
-- title:
--   Lower Bound: ker omitted Jets Linear Map ne bot
-- statement:
--   Blueprint G04: if `H_I(U) < H_I(T) + ∑_{b ∈ B₀} j_{I, ι b}(r)` with `U = q (r - 1) + d (q - 1)`,
--   then `omittedJetsLinearMap I r B₀ T` has a nonzero kernel.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/OmittedConditions.lean#L94-L106
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/OmittedConditions.lean#L94-L106

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) (B₀ : Finset (Fin d → F)) (T : ℕ)
variable [DecidableEq (Fin d → F)]
omit [DecidableEq (Fin d → F)]

theorem Nikodym.LowerBound.ker_omittedJetsLinearMap_ne_bot
    (hlt : hilbert I (Fintype.card F * (r - 1) + d * (Fintype.card F - 1)) <
      hilbert I T + ∑ b ∈ B₀, jetDim I (liftPt b) r) :
    LinearMap.ker (omittedJetsLinearMap I r B₀ T) ≠ ⊥ := by sorry
