-- Prove2me | Theorems.hex_74.hex_17.Thm_GlobalTheory_HomStab_FacePerm_pm_mulVec
-- name    : GlobalTheory.HomStab.FacePerm.pm_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:43:50.04491+00:00
-- url     : https://prove2.me/theorems/741717f5-02b2-53fe-ac04-90db939af9ee
-- title:
--   Face Perm: pm mul Vec
-- statement:
--   The Face Perm construction uses the pm mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/FaceStdSeqGLConjugateCommutingStab.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/FaceStdSeqGLConjugateCommutingStab.lean#L32-L38

import Mathlib
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_MemSplitSeqIff
import Definitions.hex_75.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KAcyclicHomology
import Definitions.hex_a2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_FaceStdSeqGLConjugateCommutingStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HomStab GlobalTheory.HomStab.FacePerm
variable (R : Type) [CommRing R] {n : ℕ}

theorem GlobalTheory.HomStab.FacePerm.pm_mulVec (f : Fin n → Fin n) (k : Fin n) :
    pm R f *ᵥ (fun a : Fin n => if a = k then (1 : R) else 0) = fun a => if a = f k then 1 else 0 := by sorry
