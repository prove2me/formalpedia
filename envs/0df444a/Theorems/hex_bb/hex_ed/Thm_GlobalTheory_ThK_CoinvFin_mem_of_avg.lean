-- Prove2me | Theorems.hex_bb.hex_ed.Thm_GlobalTheory_ThK_CoinvFin_mem_of_avg
-- name    : GlobalTheory.ThK.CoinvFin.mem_of_avg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:31:50.30674+00:00
-- url     : https://prove2.me/theorems/bbed998d-f895-5c1b-b169-28fe9517d0d1
-- title:
--   Coinv Fin: mem of avg
-- statement:
--   The Coinv Fin construction uses the mem of avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensional.lean#L76-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensional.lean#L76-L102

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology GlobalTheory.PRep
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CoinvFin
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.ThK.CoinvFin.mem_of_avg {Z : Type} [AddCommGroup Z] [Module ℂ Z] (ζ : Representation ℂ G Z) {K : Subgroup G}
    (hK : IsCompact (K : Set G)) (S : Set Z) (W : Submodule ℂ Z)
    (h : ∀ x ∈ S, ∃ K' : Subgroup G, IsOpen (K' : Set G) ∧ ∀ t, IsAvg K K' t → ∑ g ∈ t, ζ g x ∈ W) :
    ∀ x ∈ Submodule.span ℂ S, (∀ k ∈ K, ζ k x = x) → x ∈ W := by sorry
