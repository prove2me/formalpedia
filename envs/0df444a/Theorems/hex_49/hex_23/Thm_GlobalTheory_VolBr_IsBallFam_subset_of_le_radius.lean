-- Prove2me | Theorems.hex_49.hex_23.Thm_GlobalTheory_VolBr_IsBallFam_subset_of_le_radius
-- name    : GlobalTheory.VolBr.IsBallFam.subset_of_le_radius
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:31.203482+00:00
-- url     : https://prove2.me/theorems/49236f1e-a2e8-5b39-ba84-c28645867f03
-- title:
--   Is Ball Fam: subset of le radius
-- statement:
--   The Is Ball Fam construction uses the subset of le radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyLogNcardSeminormBallOneGe.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyLogNcardSeminormBallOneGe.lean#L8-L12

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_61.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallMulLeConvexityStatement
import Definitions.hex_88.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLogNcardSeminormBallOneGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.VolBr
open GlobalTheory GlobalTheory.VolBr

theorem GlobalTheory.VolBr.IsBallFam.subset_of_le_radius {G : Type} [AddCommGroup G] {Λ : AddSubgroup G} {B : ℝ → Set G}
    (h : IsBallFam Λ B) {r r' : ℝ} (hr : r ≤ r') : B r ⊆ B r' := by sorry
