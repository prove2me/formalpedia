-- Prove2me | Theorems.hex_b0.hex_74.Thm_Formalism_L2_SG_Pf_norm_tr_le
-- name    : Formalism.L2.SG.Pf.norm_tr_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:59:34.174259+00:00
-- url     : https://prove2.me/theorems/b07489f8-86ba-5769-95e3-bf5a332f64dd
-- title:
--   Pf: norm tr le
-- statement:
--   The Pf construction uses the norm tr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormalizingConstantEq.lean#L164-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormalizingConstantEq.lean#L164-L167

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_61.hex_ff.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeWeylDS
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_74.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CdHaarScale
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word} {hK : X.LevelSubgroupCharacter}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)} {cs : ColSys X u what₂} {cs' : ColSys X u' rows'}
  {hinj : Function.Injective (sharp hK cs)} {hinj' : Function.Injective (sharp hK cs')}
variable (hb : Function.Bijective (shT hinj)) (hb' : Function.Bijective (shT hinj'))

theorem Formalism.L2.SG.Pf.norm_tr_le (A : CM cs' →L[ℂ] CM cs) : ‖tr hb hb' A‖ ≤ ‖A‖ := by sorry
