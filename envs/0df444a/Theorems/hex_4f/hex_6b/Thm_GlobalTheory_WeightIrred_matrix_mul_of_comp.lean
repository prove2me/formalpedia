-- Prove2me | Theorems.hex_4f.hex_6b.Thm_GlobalTheory_WeightIrred_matrix_mul_of_comp
-- name    : GlobalTheory.WeightIrred.matrix_mul_of_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:44.543468+00:00
-- url     : https://prove2.me/theorems/4f6b3ed2-2b1d-586a-9e35-d635db5ba627
-- title:
--   Weight Irred: matrix mul of comp
-- statement:
--   The Weight Irred construction uses the matrix mul of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/WeightSpaceIrreducibleResidue.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/WeightSpaceIrreducibleResidue.lean#L24-L37

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_17.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LinearIndependentOfCommSmul
import Definitions.hex_7e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceIrreducibleResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.WeightIrred
open ThetaReal GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}

theorem GlobalTheory.WeightIrred.matrix_mul_of_comp {A M J : Type} [CommRing A] [AddCommGroup M] [Module A M] [Fintype J] (φ : o →+* A)
    (s : J → M) (uniq : ∀ c c' : J → o, ∑ l, φ (c l) • s l = ∑ l, φ (c' l) • s l → c = c')
    {u₁ u₂ u₃ : M ≃ₗ[A] M} {m₁ m₂ m₃ : Matrix J J o} (h₁ : ∀ i, u₁ (s i) = ∑ l, φ (m₁ l i) • s l)
    (h₂ : ∀ i, u₂ (s i) = ∑ l, φ (m₂ l i) • s l) (h₃ : ∀ i, u₃ (s i) = ∑ l, φ (m₃ l i) • s l) {x : o}
    (h : ∀ i, u₁ (u₂ (s i)) = φ x • u₃ (s i)) : m₁ * m₂ = x • m₃ := by sorry
