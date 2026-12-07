-- Prove2me | Theorems.hex_7b.hex_12.Thm_P2M_GlobalTheory_CjNeg_heis_negS__f9935beec8b2
-- name    : P2M_GlobalTheory_CjNeg_heis_negS__f9935beec8b2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:57:03.432123+00:00
-- url     : https://prove2.me/theorems/7b12536e-8961-5f59-bee5-7481802743ec
-- title:
--   P2 M Global Theory Cj Neg heis neg S  f9935beec8b2: P2 M Global Theory Cj Neg heis neg S  f9935beec8b2
-- statement:
--   The P2 M Global Theory Cj Neg heis neg S  f9935beec8b2 construction uses the P2 M Global Theory Cj Neg heis neg S  f9935beec8b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaHeisenbergConjugationNegHermitianSpace.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaHeisenbergConjugationNegHermitianSpace.lean#L71-L75

import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open scoped ContDiff
open GlobalTheory GlobalTheory.CjNeg
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger

theorem P2M_GlobalTheory_CjNeg_heis_negS__f9935beec8b2 {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (S T : HSp D) (w : WO S T)
    (f : WO S T → ℂ) :
    heisO ψ S T w (cj id f) = cj id (heisO ψ (GlobalTheory.ChiGrid.negSp S) T w f) := by sorry

alias «GlobalTheory».«CjNeg».«heis_negS'» := P2M_GlobalTheory_CjNeg_heis_negS__f9935beec8b2
