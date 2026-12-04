-- Prove2me | Theorems.hex_5f.hex_f9.Thm_GlobalTheory_Core_Deg_pairsDegOfType_holds
-- name    : GlobalTheory.Core.Deg.pairsDegOfType_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:09:08.095688+00:00
-- url     : https://prove2.me/theorems/5ff9c161-50bc-5f64-ad6d-0720c0e32be6
-- title:
--   Deg: pairs Deg Of Type holds
-- statement:
--   The Deg construction uses the pairs Deg Of Type holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PairsAmplitudeBoundOfTypeBound.lean#L20-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PairsAmplitudeBoundOfTypeBound.lean#L20-L91

import Mathlib
import Definitions.hex_94.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TermSumBoundOfPairsAmplitude
import Definitions.hex_0d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumLabelsOneRecord
import Definitions.hex_f4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PgCLeTwoAtRecord
import Definitions.hex_84.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanTermANonneg
import Definitions.hex_d7.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelevantSetZeroGNotIdentity
import Definitions.hex_f8.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsIdentityOfEqualFlags
import Definitions.hex_42.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolumeSpans
import Definitions.hex_dc.hex_6e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryDimensionFormula
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_3a.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FullExistsTiedHolds
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairsAmplitudeBoundOfTypeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.MainNotions.S.Cnt Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.RowsConc
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Deg
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Core.Deg.pairsDegOfType_holds : PairsDegOfType := by sorry
