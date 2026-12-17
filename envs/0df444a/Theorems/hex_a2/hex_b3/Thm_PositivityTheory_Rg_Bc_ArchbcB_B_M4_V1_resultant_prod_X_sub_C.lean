-- Prove2me | Theorems.hex_a2.hex_b3.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_V1_resultant_prod_X_sub_C
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1.resultant_prod_X_sub_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:44:56.820485+00:00
-- url     : https://prove2.me/theorems/a2b39ab2-fc43-591e-9269-32c5aa041861
-- title:
--   V1: resultant prod X sub C
-- statement:
--   The V1 construction uses the resultant prod X sub C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/InertDeltaFirstCaseEqPower.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/InertDeltaFirstCaseEqPower.lean#L71-L77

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

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1.resultant_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] {ι κ : Type*} (A : Finset ι)
    (B : Finset κ) (u : ι → R) (v : κ → R) :
    resultant (∏ i ∈ A, (X - C (u i))) (∏ j ∈ B, (X - C (v j))) = ∏ i ∈ A, ∏ j ∈ B, (u i - v j) := by sorry
