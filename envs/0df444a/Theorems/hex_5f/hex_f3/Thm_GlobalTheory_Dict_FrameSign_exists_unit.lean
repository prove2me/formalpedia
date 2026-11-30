-- Prove2me | Theorems.hex_5f.hex_f3.Thm_GlobalTheory_Dict_FrameSign_exists_unit
-- name    : GlobalTheory.Dict.FrameSign.exists_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:52:51.112141+00:00
-- url     : https://prove2.me/theorems/5ff33c17-ba5b-4041-a67d-c39e8a84da16
-- title:
--   Frame Sign: exists unit
-- statement:
--   The Frame Sign construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AnalyticFibrePrincipalBundleSignEq.lean#L39-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AnalyticFibrePrincipalBundleSignEq.lean#L39-L129

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_79.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibrePrincipalBundleSignEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.FrameSign
open GlobalTheory.CubeValues GlobalTheory.SelfCube

theorem GlobalTheory.Dict.FrameSign.exists_unit {g : ℕ} {Y : Scheme.{0}} {L : LB Y} (hL : L.IsLB) (p : (Fin g → ℂ) → (Sp ℂ ⟶ Y))
    (hp : IsHolTo Set.univ p) {K : Type} [Fintype K] (φ : K → (Y ⟶ Y)) (ε : K → ℤ)
    (lam : K → (Fin g → ℂ) → (Fin g → ℂ)) (hld : ∀ k, Differentiable ℂ (lam k))
    (hlam : ∀ k z, p z ≫ φ k = p (lam k z)) (fr : L.ι → (Fin g → ℂ) → ℂ)
    (fr_hol : ∀ j, DifferentiableOn ℂ (fr j) {z | ⊤ ≤ p z ⁻¹ᵁ L.U j})
    (fr_ne : ∀ j z, ⊤ ≤ p z ⁻¹ᵁ L.U j → fr j z ≠ 0)
    (fr_g : ∀ j j' z, ⊤ ≤ p z ⁻¹ᵁ (L.U j ⊓ L.U j') →
      fr j z = valAt' (p z) (L.U j ⊓ L.U j') (L.g j j').val * fr j' z)
    (hiso : Geo.Tor.LBIso L (LB.LinComb L φ ε)) :
    ∃ ψ : (Fin g → ℂ) → ℂ, Differentiable ℂ ψ ∧ (∀ z, ψ z ≠ 0) ∧ ∀ z z' (a₀ : ℂ) (a : K → ℂ), p z' = p z →
      (∀ i, ⊤ ≤ p z ⁻¹ᵁ L.U i → fr i z = a₀ * fr i z') →
      (∀ k i, ⊤ ≤ p (lam k z) ⁻¹ᵁ L.U i → fr i (lam k z) = a k * fr i (lam k z')) →
      ψ z' * a₀ = (∏ k, a k ^ ε k) * ψ z := by sorry
