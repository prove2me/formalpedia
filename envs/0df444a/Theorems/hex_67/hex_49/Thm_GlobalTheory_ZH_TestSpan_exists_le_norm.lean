-- Prove2me | Theorems.hex_67.hex_49.Thm_GlobalTheory_ZH_TestSpan_exists_le_norm
-- name    : GlobalTheory.ZH.TestSpan.exists_le_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:30:17.136574+00:00
-- url     : https://prove2.me/theorems/6749d644-55a7-5309-8e9b-01a75fcb26ba
-- title:
--   Test Span: exists le norm
-- statement:
--   The Test Span construction uses the exists le norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormMulLeOfIrreducible.lean#L222-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormMulLeOfIrreducible.lean#L222-L237

import Mathlib
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_28.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormMulLeOfIrreducible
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
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestSpan
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {p : ℕ} [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p)
variable {y₀} (τ : S.Test p y₀)

theorem GlobalTheory.ZH.TestSpan.exists_le_norm (hint : ∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) {α : τ.X}
    (hα : ∀ v₀, τ.q α ≤ τ.q (α + S.N • v₀)) : ∃ t ∈ S.perp τ.yy.ker, ∃ i, τ.δ * Real.exp (-(τ.q α / S.N)) ≤
      ‖∑ j, y₀ (algebraMap o S.R (S.proj _ (τ.wt α) j i)) * y₀ ⟨S.ev t j, S.ev_mem t j⟩‖ := by sorry
