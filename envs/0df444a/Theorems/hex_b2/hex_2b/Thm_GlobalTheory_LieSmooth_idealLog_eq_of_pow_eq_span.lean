-- Prove2me | Theorems.hex_b2.hex_2b.Thm_GlobalTheory_LieSmooth_idealLog_eq_of_pow_eq_span
-- name    : GlobalTheory.LieSmooth.idealLog_eq_of_pow_eq_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:37:05.089131+00:00
-- url     : https://prove2.me/theorems/b22bcf0d-6ebe-5837-b151-128974dc7de8
-- title:
--   Lie Smooth: ideal Log eq of pow eq span
-- statement:
--   The Lie Smooth construction uses the ideal Log eq of pow eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFormulaFractionalIdeal.lean#L125-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFormulaFractionalIdeal.lean#L125-L184

import Mathlib
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_7b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaExtensionEmbeddings
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WLeOneOfIsIntegral
import Definitions.hex_6a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WAddLeMax
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaFractionalIdeal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieSmooth
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LieSmooth.idealLog_eq_of_pow_eq_span (𝔞 : Submodule (𝓞 K) K) (h𝔞 : 𝔞 ≠ ⊥) {d b : 𝓞 K} {I : Ideal (𝓞 K)} {h : ℕ}
    (hd : d ≠ 0) (hI : ∀ x : K, x ∈ 𝔞 ↔ ∃ y ∈ I, (y : K) = (d : K) * x) (hh : h ≠ 0) (hb : b ≠ 0)
    (hIb : I ^ h = Ideal.span {b}) :
    idealLog 𝔞 = (h : ℝ)⁻¹ * (-∑ σ : K →+* ℂ, Real.log ‖σ b‖) - -∑ σ : K →+* ℂ, Real.log ‖σ d‖ := by sorry
