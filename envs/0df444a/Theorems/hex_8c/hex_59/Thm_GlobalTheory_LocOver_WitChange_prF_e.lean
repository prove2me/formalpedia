-- Prove2me | Theorems.hex_8c.hex_59.Thm_GlobalTheory_LocOver_WitChange_prF_e
-- name    : GlobalTheory.LocOver.WitChange.prF_e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:38:15.500489+00:00
-- url     : https://prove2.me/theorems/8c59ed0b-5d1f-5569-8e35-8cfe9f091163
-- title:
--   Wit Change: pr F e
-- statement:
--   The Wit Change construction uses the pr F e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianFrameWitnessIntegralChange.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianFrameWitnessIntegralChange.lean#L27-L38

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_9a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsInnerLatticeVectorAnisotropicStatement
import Definitions.hex_87.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeFrameUnipotentStatement
import Definitions.hex_f8.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentAddIsotropicToAnisotropicStatement
import Definitions.hex_85.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameWitnessIntegralChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.WitChange
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}

theorem GlobalTheory.LocOver.WitChange.prF_e (Fr : FrameD H r) (a : Fin r) : Fr.prF (Fr.f a.castSucc) = 0 := by sorry
