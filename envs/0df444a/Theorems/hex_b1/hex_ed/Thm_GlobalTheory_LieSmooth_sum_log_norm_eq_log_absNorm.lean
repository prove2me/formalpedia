-- Prove2me | Theorems.hex_b1.hex_ed.Thm_GlobalTheory_LieSmooth_sum_log_norm_eq_log_absNorm
-- name    : GlobalTheory.LieSmooth.sum_log_norm_eq_log_absNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:57:53.388742+00:00
-- url     : https://prove2.me/theorems/b1edbcfd-fca0-560f-8fc3-dca74ba9daf9
-- title:
--   Lie Smooth: sum log norm eq log abs Norm
-- statement:
--   The Lie Smooth construction uses the sum log norm eq log abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFormulaFractionalIdeal.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFormulaFractionalIdeal.lean#L119-L123

import Mathlib
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_7b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaExtensionEmbeddings
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WLeOneOfIsIntegral
import Definitions.hex_6a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WAddLeMax
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaFractionalIdeal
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

theorem GlobalTheory.LieSmooth.sum_log_norm_eq_log_absNorm (z : 𝓞 K) (hz : z ≠ 0) :
    ∑ σ : K →+* ℂ, Real.log ‖σ z‖ = Real.log (Ideal.absNorm (Ideal.span {z}) : ℝ) := by sorry
