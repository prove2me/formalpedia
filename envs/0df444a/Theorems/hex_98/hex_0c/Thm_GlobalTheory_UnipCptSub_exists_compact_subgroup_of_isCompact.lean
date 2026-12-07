-- Prove2me | Theorems.hex_98.hex_0c.Thm_GlobalTheory_UnipCptSub_exists_compact_subgroup_of_isCompact
-- name    : GlobalTheory.UnipCptSub.exists_compact_subgroup_of_isCompact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T21:06:19.608483+00:00
-- url     : https://prove2.me/theorems/980c04fe-20a2-580e-977d-e776a88a4ecd
-- title:
--   Unip Cpt Sub: exists compact subgroup of is Compact
-- statement:
--   The Unip Cpt Sub construction uses the exists compact subgroup of is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactUnipotentInCompactSubgroup.lean#L66-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactUnipotentInCompactSubgroup.lean#L66-L92

import Mathlib
import Definitions.hex_ad.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LongWConjApply
import Definitions.hex_76.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactSubgroup
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_99.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactUnipotentInCompactSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.WhitHered Matrix GlobalTheory.InertSupp
open GlobalTheory GlobalTheory.UnipCptSub
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.UnipCptSub.exists_compact_subgroup_of_isCompact :
    ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
      (Q : Set (GL (Fin N) k)), IsCompact Q → Q ⊆ (unipB k (Fin N) : Set (GL (Fin N) k)) →
      ∃ U₀ : Subgroup (GL (Fin N) k), IsCompact (U₀ : Set (GL (Fin N) k)) ∧ Q ⊆ (U₀ : Set (GL (Fin N) k)) := by sorry
