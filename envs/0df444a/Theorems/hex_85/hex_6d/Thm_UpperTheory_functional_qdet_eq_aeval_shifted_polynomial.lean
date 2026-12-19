-- Prove2me | Theorems.hex_85.hex_6d.Thm_UpperTheory_functional_qdet_eq_aeval_shifted_polynomial
-- name    : UpperTheory.functional_qdet_eq_aeval_shifted_polynomial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:51:57.987697+00:00
-- url     : https://prove2.me/theorems/856db710-62b4-5377-8805-fef47785e964
-- title:
--   Upper Theory: functional qdet eq aeval shifted polynomial
-- statement:
--   The Upper Theory construction uses the functional qdet eq aeval shifted polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FunctionalQdetEqAevalShiftedPolynomial.lean#L6-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FunctionalQdetEqAevalShiftedPolynomial.lean#L6-L62

import Definitions.hex_9d.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CapRDefs
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_29.hex_b2.Def_Development_AutomorphicArithmetic_WhittakerHecke_FunctionalQdetEqAevalShiftedPolynomial
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW

theorem UpperTheory.functional_qdet_eq_aeval_shifted_polynomial :
    ∀ (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ) (X : Fin n → Fin n → A) (j : A) (l : A →ₗ[ℂ] ℂ) (p : Polynomial ℂ),
          (∀ i k, Commute (X i k) j) → (∀ (c : ℂ) (a : A), l (Formalism.REAL.qdet (fun i k => X i k - if i = k then j else 0) c * a) = p.eval c * l a) →
          ∀ v : ℂ, l (Formalism.REAL.qdet X v) = l (Polynomial.aeval j (p.comp (Polynomial.X + Polynomial.C v))) := by sorry
