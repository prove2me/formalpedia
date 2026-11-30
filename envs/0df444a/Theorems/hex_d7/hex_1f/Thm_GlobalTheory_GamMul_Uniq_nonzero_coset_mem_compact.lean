-- Prove2me | Theorems.hex_d7.hex_1f.Thm_GlobalTheory_GamMul_Uniq_nonzero_coset_mem_compact
-- name    : GlobalTheory.GamMul.Uniq.nonzero_coset_mem_compact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:48:23.410219+00:00
-- url     : https://prove2.me/theorems/d71f8221-0f09-5ebf-8156-a47e158db492
-- title:
--   Uniq: nonzero coset mem compact
-- statement:
--   The Uniq construction uses the nonzero coset mem compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L184-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L184-L198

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

theorem GlobalTheory.GamMul.Uniq.nonzero_coset_mem_compact {N B : Subgroup G} {T : Set (G → ℂ)}
    (hT : ∀ F, F ∈ T ↔ (∀ u ∈ N, ∀ g, F (u * g) = F g) ∧ IsLocallyConstant F ∧
      ∃ C : Set G, IsCompact C ∧ C ⊆ B ∧ ∀ g, F g ≠ 0 → ∃ u ∈ N, ∃ c ∈ C, g = u * c)
    (h2 : ∀ K : Subgroup G, K ≤ B → IsCompact (K : Set G) → IsOpen ((Subtype.val : B → G) ⁻¹' K) →
      IsClopen {g : G | ∃ u ∈ N, ∃ c ∈ K, g = u * c})
    {P : Subgroup G} (hPB : P ≤ B) (hPc : IsCompact (P : Set G))
    (hPo : IsOpen ((Subtype.val : B → G) ⁻¹' P)) :
    (ncos N P).indicator (fun _ => (1 : ℂ)) ∈ T := by sorry
