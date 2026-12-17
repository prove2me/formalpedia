-- Prove2me | Theorems.hex_c6.hex_7e.Thm_GlobalTheory_T_product_formula_fractional_ideal
-- name    : GlobalTheory.T.product_formula_fractional_ideal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:25:50.223869+00:00
-- url     : https://prove2.me/theorems/c67e40a8-ca27-567a-a61e-d24edb2eb188
-- title:
--   T: product formula fractional ideal
-- statement:
--   The T construction uses the product formula fractional ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFormulaFractionalIdealStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFormulaFractionalIdealStatement.lean#L12-L13

import Mathlib
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaFractionalIdeal
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_4f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaFractionalIdealStatement
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.product_formula_fractional_ideal : ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] (φ : F →+* K) (𝔞 : Submodule (𝓞 K) K), 𝔞.FG → 𝔞 ≠ ⊥ → (Function.support fun v : HeightOneSpectrum (𝓞 F) => ∑ θ : EmbOver φ, Real.log (⨆ a : 𝔞, (extOf v).w (θ.1 a))).Finite ∧ ∑ᶠ v : HeightOneSpectrum (𝓞 F), ∑ θ : EmbOver φ, Real.log (⨆ a : 𝔞, (extOf v).w (θ.1 a)) = idealLog 𝔞 := by sorry
