-- Prove2me | Theorems.hex_c4.hex_9e.Thm_GlobalTheory_DualGramInterp_mixDual_inv_mul
-- name    : GlobalTheory.DualGramInterp.mixDual_inv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:59:44.983016+00:00
-- url     : https://prove2.me/theorems/c49e2bb9-bc24-56b6-8341-017593d6ffa8
-- title:
--   Dual Gram Interp: mix Dual inv mul
-- statement:
--   The Dual Gram Interp construction uses the mix Dual inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedNormInterpolationBound.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedNormInterpolationBound.lean#L66-L75

import Mathlib
import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_5c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedNormInterpolationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.MetFam GlobalTheory.ShFam GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DualGramInterp
open Matrix
variable {k : ℕ}

theorem GlobalTheory.DualGramInterp.mixDual_inv_mul {M₀ M : Matrix (Fin k) (Fin k) ℂ} (h₀ : M₀.PosDef) (h : M.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (GradedNorm.mixDual t M₀ M)⁻¹ * M = 1 + ((1 : ℂ) - t) • (M₀⁻¹ * M - 1) := by sorry
