-- Prove2me | Theorems.hex_a4.hex_0a.Thm_GlobalTheory_FlagPush_perm_submonoid_eq_top_of_adj
-- name    : GlobalTheory.FlagPush.perm_submonoid_eq_top_of_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:57:30.361737+00:00
-- url     : https://prove2.me/theorems/a40a2bd7-f7d1-50ad-9190-052db969b723
-- title:
--   Flag Push: perm submonoid eq top of adj
-- statement:
--   The Flag Push construction uses the perm submonoid eq top of adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearFormAlternatingOfAdjacentSwapBlocks.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearFormAlternatingOfAdjacentSwapBlocks.lean#L11-L22

import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_03.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearFormAlternatingOfAdjacentSwapBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagPush

theorem GlobalTheory.FlagPush.perm_submonoid_eq_top_of_adj (k : ℕ) (T : Submonoid (Equiv.Perm (Fin k)))
    (h : ∀ a b : Fin k, (b : ℕ) = a + 1 → Equiv.swap a b ∈ T) : T = ⊤ := by sorry
