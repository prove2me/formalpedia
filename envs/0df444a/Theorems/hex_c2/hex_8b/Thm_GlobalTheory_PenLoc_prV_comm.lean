-- Prove2me | Theorems.hex_c2.hex_8b.Thm_GlobalTheory_PenLoc_prV_comm
-- name    : GlobalTheory.PenLoc.prV_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:34:22.322289+00:00
-- url     : https://prove2.me/theorems/c28b03f3-356a-5cda-9a13-6dc7dd427856
-- title:
--   Pen Loc: pr V comm
-- statement:
--   The Pen Loc construction uses the pr V comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryTupleFreeValue.lean#L297-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryTupleFreeValue.lean#L297-L309

import Mathlib
import Definitions.hex_45.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepBeforeLastEqSSucc
import Definitions.hex_4e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TupleFreeLevelLeCompact
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_68.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnKernelDataCompatibleStepCharts
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdAtKStdOfTwist
import Definitions.hex_4e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPrimeRationalCosetSameOrbitIffLevel
import Definitions.hex_07.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdeleProjectionIntegralReduction
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceProjectionEqOfPrimeComponentEq
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSwapR
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTwistLocalData
import Definitions.hex_bf.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BcPrVMemLevelVLOfMoves
import Definitions.hex_38.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTupleFreeValue
import Theorems.hex_c5.hex_70.Thm_Formalism_CyclotomicNorms_PrismSpan_comm
import Theorems.hex_22.hex_62.Thm_Formalism_FG_FormalGroupCoefficients_comm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm
import Theorems.hex_16.hex_14.Thm_GlobalTheory_FinWeilO_IsLatRep_comm
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_5a.hex_e7.Thm_PI_StabSplit_Alg_comm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepData GlobalTheory.SplitWeil
open ValuativeRel
open GlobalTheory GlobalTheory.PenLoc
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option synthInstance.maxHeartbeats 200000

theorem GlobalTheory.PenLoc.prV_comm (v : GlobalTheory.FinPl.Pl D) (z : Af ↥D.host.F ⊗[↥D.host.F] D.host.E) :
    Formalism.UG.prV (E := D.host.E) v ((Algebra.TensorProduct.comm (↥D.host.F) (Af ↥D.host.F) D.host.E) z) =
      (Algebra.TensorProduct.comm _ _ _) (GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.compFin D v z) := by sorry
