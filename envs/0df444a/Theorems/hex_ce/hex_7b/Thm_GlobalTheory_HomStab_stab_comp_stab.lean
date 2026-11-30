-- Prove2me | Theorems.hex_ce.hex_7b.Thm_GlobalTheory_HomStab_stab_comp_stab
-- name    : GlobalTheory.HomStab.stab_comp_stab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:22:33.460384+00:00
-- url     : https://prove2.me/theorems/ce7b755b-e9fd-5f10-8170-c0668487379d
-- title:
--   Hom Stab: stab comp stab
-- statement:
--   The Hom Stab construction uses the stab comp stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/StandardSeqPointCompSplitSeqDifferential.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/StandardSeqPointCompSplitSeqDifferential.lean#L27-L31

import Mathlib
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_MemSplitSeqIff
import Definitions.hex_75.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KAcyclicHomology
import Definitions.hex_7c.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_HMapSumZsmulAdd
import Definitions.hex_9c.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PtHCompPermMapOfEquivariant
import Definitions.hex_a2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_FaceStdSeqGLConjugateCommutingStab
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_StandardSeqPointCompSplitSeqDifferential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
open GlobalTheory GlobalTheory.HomStab

theorem GlobalTheory.HomStab.stab_comp_stab (R : Type) [CommRing R] (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hac : a ≤ c) :
    (stab R b c hbc).comp (stab R a b hab) = stab R a c hac := by sorry
