-- Prove2me | Theorems.hex_c7.hex_78.Thm_GlobalTheory_CompanionTheory_BZRes_exists_nhds_one_tube
-- name    : GlobalTheory.CompanionTheory.BZRes.exists_nhds_one_tube
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:49:42.285257+00:00
-- url     : https://prove2.me/theorems/c778f071-29cf-5bf1-ab0a-c5f5126fb6d5
-- title:
--   BZRes: exists nhds one tube
-- statement:
--   The BZRes construction uses the exists nhds one tube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionConstructedFromDoubleCoset.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionConstructedFromDoubleCoset.lean#L8-L11

import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_03.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideTail
import Definitions.hex_cf.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionConstructedFromDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes

theorem GlobalTheory.CompanionTheory.BZRes.exists_nhds_one_tube {G : Type} [Group G] [TopologicalSpace G] {C : Set G} (hC : IsCompact C)
    {n : Set (G × G)} (hn : IsOpen n) (h : ∀ c ∈ C, (c, (1 : G)) ∈ n) :
    ∃ O ∈ 𝓝 (1 : G), ∀ c ∈ C, ∀ u ∈ O, (c, u) ∈ n := by sorry
