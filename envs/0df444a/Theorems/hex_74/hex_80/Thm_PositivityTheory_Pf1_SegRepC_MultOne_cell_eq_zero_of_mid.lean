-- Prove2me | Theorems.hex_74.hex_80.Thm_PositivityTheory_Pf1_SegRepC_MultOne_cell_eq_zero_of_mid
-- name    : PositivityTheory.Pf1.SegRepC.MultOne.cell_eq_zero_of_mid
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:40:33.199354+00:00
-- url     : https://prove2.me/theorems/7480b166-8f36-5575-b8ec-889a0b09cfde
-- title:
--   Mult One: cell eq zero of mid
-- statement:
--   The Mult One construction uses the cell eq zero of mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/MultOne.lean#L61-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/MultOne.lean#L61-L82

import Mathlib
import Definitions.hex_59.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegTwo
import Definitions.hex_90.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosOfSocle
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_73.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_MultOne
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.SegRepC PositivityTheory.Pf1.SegRepC.MultOne
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Pf1.SegRepC.MultOne.cell_eq_zero_of_mid (hG : GeometricLemma) {d l : ℕ} (hd : 0 < d) (σ : IrrRep (GL (Fin d) k))
    (hσ : IsCuspidal σ.ρ) (b : SizeMatrix (fun _ : Fin l => Fin d) (fun _ : Fin l => Fin d))
    (f : ∀ i, (Σ j, Fin (b.1 i j)) ≃ Fin d) (g : ∀ j, (Σ i, Fin (b.1 i j)) ≃ Fin d)
    (h : ∃ i j, 0 < b.1 i j ∧ b.1 i j < d) :
    jhMult (piTensor (segTerm σ.ρ l)) (cellFunctor f g (piTensor (segTerm σ.ρ l))) = 0 := by sorry
