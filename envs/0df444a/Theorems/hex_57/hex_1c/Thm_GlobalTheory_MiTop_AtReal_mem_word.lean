-- Prove2me | Theorems.hex_57.hex_1c.Thm_GlobalTheory_MiTop_AtReal_mem_word
-- name    : GlobalTheory.MiTop.AtReal.mem_word
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:56:50.336607+00:00
-- url     : https://prove2.me/theorems/571ce543-67ed-51c8-bebd-ad2310e1131c
-- title:
--   At Real: mem word
-- statement:
--   The At Real construction uses the mem word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/JointStarProductNonvanishing.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/JointStarProductNonvanishing.lean#L89-L92

import Mathlib
import Definitions.hex_97.hex_73.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairForm
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_55.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsConjVec
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MiStar2OfAnchored
import Definitions.hex_12.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateVectorCentralTwistStatement
import Definitions.hex_2f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BottomRelationOfPinStatement
import Definitions.hex_f3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColCrdHolds
import Definitions.hex_6b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BottomHypothesisMatchingCentral
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateVectorPairFormStatement
import Definitions.hex_b0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PostOnMemEEatOfCenter
import Definitions.hex_4d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodBoundIff
import Definitions.hex_18.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JointStarProductNonvanishing
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MiTop
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.AtReal
open Formalism.IndefR.Links
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX}

theorem GlobalTheory.MiTop.AtReal.mem_word (W : RealPack ex) (m : (W.Q.F.fc (cxW W).zs).Dc.Mem) : ∃ u, HEq m (W.P.I.wU u) := by sorry
