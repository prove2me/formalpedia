-- Prove2me | Theorems.hex_90.hex_a6.Thm_UpperTheory_Dv_CoinvFin_mem_fixed
-- name    : UpperTheory.Dv.CoinvFin.mem_fixed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:49:30.51981+00:00
-- url     : https://prove2.me/theorems/90a642d4-0d4b-5751-a965-432a40b5d20f
-- title:
--   Coinv Fin: mem fixed
-- statement:
--   The Coinv Fin construction uses the mem fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CoinvFin.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CoinvFin.lean#L36-L37

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_09.hex_18.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CoinvFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Topology Filter
open UpperTheory UpperTheory.Dv UpperTheory.Dv.CoinvFin
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.Dv.CoinvFin.mem_fixed {ρ : Representation ℂ G V} {K : Subgroup G} {v : V} : v ∈ fixed ρ K ↔ ∀ k ∈ K, ρ k v = v := by sorry
