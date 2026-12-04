-- Prove2me | Theorems.hex_a8.hex_d8.Thm_GlobalTheory_NormalFramesLevels_vertexAt_of_transport
-- name    : GlobalTheory.NormalFramesLevels.vertexAt_of_transport
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:06:30.908556+00:00
-- url     : https://prove2.me/theorems/a8d8a821-216f-5ce7-b072-9d92aacd61e9
-- title:
--   Normal Frames Levels: vertex At of transport
-- statement:
--   The Normal Frames Levels construction uses the vertex At of transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FramesExistG2OfStandardLattices.lean#L209-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FramesExistG2OfStandardLattices.lean#L209-L244

import Mathlib
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_90.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAuxiliaryHyperbolicVectors
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExistG2OfStandardLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.NormalFramesLevels
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.StdFrames Formalism.IndefR.Mi
variable {D : D7}

theorem GlobalTheory.NormalFramesLevels.vertexAt_of_transport (Pg : Finset (Pl D.host.E)) (j : ℕ) (hr : (D.sp.Y 0).rank = (D.sp.W j).rank)
    (βY0 : GL (Fin (D.sp.Y 0).rank) (Ef D)) (βW : GL (Fin (D.sp.W j).rank) (Ef D))
    (ht : Transport Pg (D.sp.W j) (D.sp.Y 0) βW βY0) :
    ∃ (e : Fin (D.sp.Y 0).rank ≃ Fin (D.sp.W j).rank) (ι : GL (Fin (D.sp.W j).rank) (Ef D)),
      VertexAt j βY0 βW e ι Pg := by sorry
