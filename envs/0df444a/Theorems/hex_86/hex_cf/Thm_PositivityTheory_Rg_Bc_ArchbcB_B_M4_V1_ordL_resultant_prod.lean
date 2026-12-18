-- Prove2me | Theorems.hex_86.hex_cf.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_V1_ordL_resultant_prod
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1.ordL_resultant_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:43:52.226528+00:00
-- url     : https://prove2.me/theorems/86cfb41a-86c2-5aa8-a431-f86dec18a86f
-- title:
--   V1: ord L resultant prod
-- statement:
--   The V1 construction uses the ord L resultant prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/InertDeltaFirstCaseEqPower.lean#L79-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/InertDeltaFirstCaseEqPower.lean#L79-L88

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_84.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_InertDeltaFirstCaseEqPower
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
open PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1.ordL_resultant_prod {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {a b : ℕ}
    (u : Fin a → L) (v : Fin b → L) (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0)
    (h : ∀ i j, ordL (u i) ≠ ordL (v j)) :
    ordL (resultant (∏ i, (X - C (u i))) (∏ j, (X - C (v j)))) =
      ∑ i, ∑ j, min (ordL (u i)) (ordL (v j)) := by sorry
