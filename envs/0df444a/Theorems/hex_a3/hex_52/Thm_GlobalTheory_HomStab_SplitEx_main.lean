-- Prove2me | Theorems.hex_a3.hex_52.Thm_GlobalTheory_HomStab_SplitEx_main
-- name    : GlobalTheory.HomStab.SplitEx.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:23.186359+00:00
-- url     : https://prove2.me/theorems/a352cf69-2696-592d-bd19-dc51cb405e30
-- title:
--   Split Ex: main
-- statement:
--   The Split Ex construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SplitSequenceRepComplexExact.lean#L11-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SplitSequenceRepComplexExact.lean#L11-L69

import Mathlib
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_MemSplitSeqIff
import Definitions.hex_75.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KAcyclicHomology
import Definitions.hex_13.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryCompBoundaryApply
import Definitions.hex_01.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SplitSetPermRepChainsIsoSplitSeqChains
import Definitions.hex_2a.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SplitSequenceRepComplexExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
open GlobalTheory GlobalTheory.HomStab GlobalTheory.HomStab.SplitEx

theorem GlobalTheory.HomStab.SplitEx.main : ∀ (R : Type) [CommRing R] (n : ℕ), (∀ p, splitD R n (p + 1) ≫ splitD R n p = 0) ∧
    (ExactAt (splitSeq R n) 0 → Function.Surjective (splitD R n 0).hom) ∧
    ∀ p, ExactAt (splitSeq R n) (p + 1) → Function.Exact (splitD R n (p + 1)).hom (splitD R n p).hom := by sorry
