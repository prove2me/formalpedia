-- Prove2me | Theorems.hex_9c.hex_23.Thm_GlobalTheory_QFinMain_qFin_of_pin
-- name    : GlobalTheory.QFinMain.qFin_of_pin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:26:44.931515+00:00
-- url     : https://prove2.me/theorems/9c23b3c3-dc2d-50b1-997f-604fd8ba8f4f
-- title:
--   QFin Main: q Fin of pin
-- statement:
--   The QFin Main construction uses the q Fin of pin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawFiniteCellsAtTwistPlacesOfLocalFactorisati.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawFiniteCellsAtTwistPlacesOfLocalFactorisati.lean#L17-L22

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_45.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocK
import Definitions.hex_3a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistChainLevelProductOverPlacesCompactOpenStatement
import Definitions.hex_d2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistChainLevelProductInverseScalarLawsStatement
import Definitions.hex_6c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstVariableSupportFiniteCellsAtTwistPlacesStatement
import Definitions.hex_28.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawFiniteCellsAtTwistPlacesOfLocalFactorisati
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QFinMain

theorem GlobalTheory.QFinMain.qFin_of_pin : ∀ (D : D7) (c : Comm D) (v : VCom c) (t : Tup c) (w : VTup t), c.Is → t.Is → v.Is → WeilOK (t := t) v → QPin v w → QFin v w := by sorry
