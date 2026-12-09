-- Prove2me | Theorems.hex_8e.hex_f7.Thm_DynBrooks_complete_fresh_coin_demand
-- name    : DynBrooks.complete_fresh_coin_demand
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T12:49:45.583995+00:00
-- url     : https://prove2.me/theorems/8ef780e2-3dbd-5b3e-ba32-2ecd00e18b03
-- title:
--   Complete a predictable partial coin trace to a fresh route covering every address after stopping
-- statement:
--   A simulation may request a virtual address after each finite chronological prefix or stop requesting words. Assume that actual requests form an initial segment and use distinct addresses on every tape. There is a total predictable route that is injective on every chronological tape. Reading any bank along this route agrees with that bank on every actual request. On each chronological tape where requests stop, the route is a bijection of $\mathbb N$, even when the last real request occurs at a tape-dependent time.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original combinatorial auxiliary lemma for chronological word-RAM coins in the two-copy simulation (Time and success probability, lines 2286–2303).

import Definitions.hex_da.hex_8a.Def_DynBrooks_PartialCoinTrace

namespace DynBrooks

theorem complete_fresh_coin_demand {w : ℕ} (g : CoinDemand w) (hg : FreshDemand g) :
    ∃ f : CoinRoute w, (∀ ω, Function.Injective (routeAddr f ω)) ∧
      (∀ v, DemandMatches g (routedRead f v) v) ∧
      ∀ ω, (∃ n, demandAt g ω n = none) → Function.Surjective (routeAddr f ω) := by sorry

end DynBrooks
