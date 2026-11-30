-- Prove2me | Theorems.hex_6a.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_relIndex_ne_zero_of_isCompact_of_relOpen
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.relIndex_ne_zero_of_isCompact_of_relOpen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:39:46.926205+00:00
-- url     : https://prove2.me/theorems/6a13270f-c0eb-5493-a3c4-cab40a98d266
-- title:
--   Cmp: rel Index ne zero of is Compact of rel Open
-- statement:
--   The Cmp construction uses the rel Index ne zero of is Compact of rel Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/RelIndexNeZeroOfIsCompactOfRelOpen.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/RelIndexNeZeroOfIsCompactOfRelOpen.lean#L8-L29

import Mathlib
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexNeZeroOfIsCompactOfRelOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp

theorem GlobalTheory.CompanionTheory.Ar.Cmp.relIndex_ne_zero_of_isCompact_of_relOpen :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (S K K' : Subgroup G),
      K' ≤ S → IsCompact (K' : Set G) →
      (∃ O : Set G, IsOpen O ∧ O ∩ (S : Set G) = (K : Set G)) → K.relIndex K' ≠ 0 := by sorry
