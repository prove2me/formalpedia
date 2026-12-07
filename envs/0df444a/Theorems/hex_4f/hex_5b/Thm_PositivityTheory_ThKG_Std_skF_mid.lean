-- Prove2me | Theorems.hex_4f.hex_5b.Thm_PositivityTheory_ThKG_Std_skF_mid
-- name    : PositivityTheory.ThKG.Std.skF_mid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:15:09.652325+00:00
-- url     : https://prove2.me/theorems/4f5b92ab-6511-5d34-995e-7f13cd6aee6d
-- title:
--   Std: sk F mid
-- statement:
--   The Std construction uses the sk F mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/ExistsVol.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/ExistsVol.lean#L61-L64

import Definitions.hex_bf.hex_33.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_ConeVal
import Definitions.hex_81.hex_2b.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_SmallFSing
import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
import Definitions.hex_57.hex_15.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitCharacterFacts
import Definitions.hex_26.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ResCardAndUniformizer
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_89.hex_a4.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_ExistsVol
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Std
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK.SplitDict PositivityTheory.ThKG.StdDict PositivityTheory.ThKG.Loc MeasureTheory ValuativeRel Topology GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E}
open PositivityTheory.ThK.SplitLoc
attribute [local instance] PositivityTheory.ThKG.Std.measFv
attribute [local instance] PositivityTheory.ThKG.Std.borelFv
attribute [local instance] PositivityTheory.ThKG.Std.scFv

theorem PositivityTheory.ThKG.Std.skF_mid (b : ℕ) : skF (rfl : b + 2 = b + 2) (0 : Fin (b + 2)).1 (Fin.last (b + 1)).1 = mid := by sorry
