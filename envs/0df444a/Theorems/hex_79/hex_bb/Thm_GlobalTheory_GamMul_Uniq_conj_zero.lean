-- Prove2me | Theorems.hex_79.hex_bb.Thm_GlobalTheory_GamMul_Uniq_conj_zero
-- name    : GlobalTheory.GamMul.Uniq.conj_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:17.439165+00:00
-- url     : https://prove2.me/theorems/79bb7796-9bde-5630-8e2e-22572a38d3d0
-- title:
--   Uniq: conj zero
-- statement:
--   The Uniq construction uses the conj zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L397-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L397-L440

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Uniq
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.GamMul.Uniq.conj_zero {N B K₀ : Subgroup G} {T : Set (G → ℂ)}
    (hT : ∀ F, F ∈ T ↔ (∀ u ∈ N, ∀ g, F (u * g) = F g) ∧ IsLocallyConstant F ∧
      ∃ C : Set G, IsCompact C ∧ C ⊆ B ∧ ∀ g, F g ≠ 0 → ∃ u ∈ N, ∃ c ∈ C, g = u * c)
    (h2 : ∀ K : Subgroup G, K ≤ B → IsCompact (K : Set G) → IsOpen ((Subtype.val : B → G) ⁻¹' K) →
      IsClopen {g : G | ∃ u ∈ N, ∃ c ∈ K, g = u * c})
    {I : (G → ℂ) → ℂ}
    (hlin : ∀ F ∈ T, ∀ F' ∈ T, ∀ c c' : ℂ, I (fun g => c * F g + c' * F' g) = c * I F + c' * I F')
    (hinv : ∀ F ∈ T, ∀ x ∈ B, I (fun g => F (g * x)) = I F)
    (h3 : ∀ U ∈ nhds (1 : G), ∃ K : Subgroup G, K ≤ K₀ ∧ IsCompact (K : Set G) ∧
      IsOpen ((Subtype.val : B → G) ⁻¹' K) ∧ (K : Set G) ⊆ U ∧ ∀ x ∈ K₀, ∀ y ∈ K, x * y * x⁻¹ ∈ K)
    (hK₀B : K₀ ≤ B) (hK₀c : IsCompact (K₀ : Set G)) (hK₀o : IsOpen ((Subtype.val : B → G) ⁻¹' K₀))
    (h0 : I ((ncos N K₀).indicator fun _ => (1 : ℂ)) = 0)
    {K : Subgroup G} (hKK₀ : K ≤ K₀) (hKc : IsCompact (K : Set G))
    (hKo : IsOpen ((Subtype.val : B → G) ⁻¹' K)) {c : G} (hc : c ∈ B) :
    I ((ncos N (cj c K)).indicator fun _ => (1 : ℂ)) = 0 := by sorry
