-- Prove2me | Theorems.hex_64.hex_c9.Thm_GlobalTheory_RealQuotBot_det_unitary_ne_zero
-- name    : GlobalTheory.RealQuotBot.det_unitary_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:03.502436+00:00
-- url     : https://prove2.me/theorems/64c90e9b-d4aa-593e-886e-3f5f95be39dc
-- title:
--   Real Quot Bot: det unitary ne zero
-- statement:
--   The Real Quot Bot construction uses the det unitary ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainFrameSignatureData.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainFrameSignatureData.lean#L34-L39

import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrientedPairFockMapsLieEquivariant
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_2a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalHermitianFrameSignsPosOfDefiniteStatement
import Definitions.hex_c1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleWeightNaturalStatement
import Definitions.hex_8c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnSubstitutionUnitaryOfKillsLieCoinvariantsStatement
import Definitions.hex_48.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomRowTransportContragredientStatement
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrientedPairFockMapsLieEquivariant
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_2a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalHermitianFrameSignsPosOfDefiniteStatement
import Definitions.hex_c1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleWeightNaturalStatement
import Definitions.hex_8c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnSubstitutionUnitaryOfKillsLieCoinvariantsStatement
import Definitions.hex_48.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomRowTransportContragredientStatement
import Definitions.hex_b0.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainFrameSignatureData
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct

theorem GlobalTheory.RealQuotBot.det_unitary_ne_zero {n : ℕ} (g : Matrix.unitaryGroup (Fin n) ℂ) :
    (g : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := by sorry
