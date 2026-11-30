-- Prove2me | Theorems.hex_b4.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_relIndex_ratio_cocycle
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.relIndex_ratio_cocycle
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:39:48.77405+00:00
-- url     : https://prove2.me/theorems/b401e135-b781-577a-bf1b-5af4fed67198
-- title:
--   Cmp: rel Index ratio cocycle
-- statement:
--   The Cmp construction uses the rel Index ratio cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/RelIndexRatioCocycle.lean#L8-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/RelIndexRatioCocycle.lean#L8-L40

import Mathlib
import Definitions.hex_78.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexRatioCocycle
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

theorem GlobalTheory.CompanionTheory.Ar.Cmp.relIndex_ratio_cocycle : ∀ (G : Type) [Group G] (A B C : Subgroup G), A.relIndex B ≠ 0 → B.relIndex A ≠ 0 → B.relIndex C ≠ 0 → C.relIndex B ≠ 0 → A.relIndex C ≠ 0 ∧ C.relIndex A ≠ 0 ∧ B.relIndex A * C.relIndex B * A.relIndex C = A.relIndex B * B.relIndex C * C.relIndex A := by sorry
