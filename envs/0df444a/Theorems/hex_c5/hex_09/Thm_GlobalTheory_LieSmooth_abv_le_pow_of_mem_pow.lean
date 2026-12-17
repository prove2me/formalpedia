-- Prove2me | Theorems.hex_c5.hex_09.Thm_GlobalTheory_LieSmooth_abv_le_pow_of_mem_pow
-- name    : GlobalTheory.LieSmooth.abv_le_pow_of_mem_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:57:49.447107+00:00
-- url     : https://prove2.me/theorems/c509af2a-b4cf-5e22-b351-a999b986b83e
-- title:
--   Lie Smooth: abv le pow of mem pow
-- statement:
--   The Lie Smooth construction uses the abv le pow of mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFormulaFractionalIdeal.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFormulaFractionalIdeal.lean#L62-L75

import Mathlib
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_7b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaExtensionEmbeddings
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WLeOneOfIsIntegral
import Definitions.hex_6a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WAddLeMax
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaFractionalIdeal
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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
omit [NumberField K]

theorem GlobalTheory.LieSmooth.abv_le_pow_of_mem_pow (u : AbsoluteValue K ℝ) (hu : ∀ x y, u (x + y) ≤ max (u x) (u y))
    (h1 : ∀ x : 𝓞 K, u x ≤ 1) (I : Ideal (𝓞 K)) {T : ℝ} (hT : ∀ y ∈ I, u y ≤ T) (h : ℕ) :
    ∀ y ∈ I ^ h, u y ≤ T ^ h := by sorry
