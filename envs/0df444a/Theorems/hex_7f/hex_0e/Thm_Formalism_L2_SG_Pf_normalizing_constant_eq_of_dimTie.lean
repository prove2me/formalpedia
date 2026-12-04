-- Prove2me | Theorems.hex_7f.hex_0e.Thm_Formalism_L2_SG_Pf_normalizing_constant_eq_of_dimTie
-- name    : Formalism.L2.SG.Pf.normalizing_constant_eq_of_dimTie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:59:05.976156+00:00
-- url     : https://prove2.me/theorems/7f0e1355-54a5-5a04-86e7-e0a312fc10b4
-- title:
--   Pf: normalizing constant eq of dim Tie
-- statement:
--   The Pf construction uses the normalizing constant eq of dim Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormalizingConstantEq.lean#L202-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormalizingConstantEq.lean#L202-L204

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
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} {Y : Full X} (hF : FinX Y)
include hF

theorem Formalism.L2.SG.Pf.normalizing_constant_eq_of_dimTie {u : D.what₂.Word} (hd : DimTie (X := X) u) : c0X X u (Y.FN u) = Formalism.MainNotions.S.c0 (sOf hF) u := by sorry
