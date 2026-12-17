-- Prove2me | Theorems.hex_ac.hex_8b.Thm_P2M_GlobalTheory_LineFB_latO_negSp_le__8aecb32e9663
-- name    : P2M_GlobalTheory_LineFB_latO_negSp_le__8aecb32e9663
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:57:20.160264+00:00
-- url     : https://prove2.me/theorems/ac8ba398-e1e5-5824-951e-e0e529e5c673
-- title:
--   P2 M Global Theory Line FB lat O neg Sp le  8aecb32e9663: P2 M Global Theory Line FB lat O neg Sp le  8aecb32e9663
-- statement:
--   The P2 M Global Theory Line FB lat O neg Sp le  8aecb32e9663 construction uses the P2 M Global Theory Line FB lat O neg Sp le  8aecb32e9663 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiDepthLatticeLineComponentsMem.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiDepthLatticeLineComponentsMem.lean#L25-L33

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_1d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSelfDualLatticeOfMemAllLatticeCompletionsStatement
import Definitions.hex_48.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittCoreEmbeddingMulVecMemLatticeOfSplitsStatement
import Definitions.hex_4b.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittCoreProjectionMemLatticeOfSplitsStatement
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalSummandProjectionMemLatticeOfSplitsStatement
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalMatrixSandwichMemCompletedHomLatticeSelfStatement
import Definitions.hex_cb.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalMatrixSandwichMemCompletedIdealLatticeHoStatement
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedHomLatticeModulusDepthMemShiftStatement
import Definitions.hex_95.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiDepthLatticeLineComponentsMem
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.LineFB

theorem P2M_GlobalTheory_LineFB_latO_negSp_le__8aecb32e9663 {D : D7} (S T : HSp D) (LS : Set (Fin S.rank → D.host.E)) (LT : Set (Fin T.rank → D.host.E))
    (P : HeightOneSpectrum (𝓞 D.host.F) → Prop) : latO (negSp S) T LS LT P ≤ latO S T LS LT P := by sorry

alias «GlobalTheory».«LineFB».«latO_negSp_le'» := P2M_GlobalTheory_LineFB_latO_negSp_le__8aecb32e9663
