-- Prove2me | Theorems.hex_be.hex_bb.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_finrank_one_of_bij__a57de72e7ded
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_SatW_finrank_one_of_bij__a57de72e7ded
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:10:17.059134+00:00
-- url     : https://prove2.me/theorems/bebb681b-8d44-5641-a322-f1bb2d571504
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Sat W finrank one of bij  a57de72e7ded: P2 M Formalism Main Notions Unused Slot80 Sat W finrank one of bij  a57de72e7ded
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Sat W finrank one of bij  a57de72e7ded construction uses the P2 M Formalism Main Notions Unused Slot80 Sat W finrank one of bij  a57de72e7ded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L282-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L282-L284

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem P2M_Formalism_MainNotions_UnusedSlot80_SatW_finrank_one_of_bij__a57de72e7ded (h : Function.Bijective (algebraMap K₀ K)) : Module.finrank K₀ K = 1 := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«SatW».«finrank_one_of_bij'» := P2M_Formalism_MainNotions_UnusedSlot80_SatW_finrank_one_of_bij__a57de72e7ded
