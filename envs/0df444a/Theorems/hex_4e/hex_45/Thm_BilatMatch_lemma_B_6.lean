-- Prove2me | Theorems.hex_4e.hex_45.Thm_BilatMatch_lemma_B_6
-- name    : BilatMatch.lemma_B_6
-- status  : Proved
-- author  : @plainreed
-- created : 2026-11-29T03:56:36.43452+00:00
-- url     : https://prove2.me/theorems/4e45ce4a-cf4c-55e7-8f65-1c148df843c9
-- title:
--   Lemma B.6 — fixed-multiplier transfer from finite priors to general priors in a finite market
-- statement:
--   Fix nonnegative multipliers $α,β$ and a valid matching market with finitely many buyers and sellers and finite expected first-best gains. Keep its compatibility graph and downward-closed family of feasible matchings fixed. Suppose that replacing all buyer and seller priors by any independent finitely supported probability laws of finite first-best value gives $V_α ≥ β \mathrm{FB}$. Then the same inequality holds for the original independent Borel priors. The finite-first-best guard in the premise is automatic for finite agents with finitely supported priors. The benchmark uses whole-line report domains.
-- source:
--   Z. Liu, Y. Qin and Z. Wang, From Bilateral Trade to Matching Markets: Sharp Gains from Trade, held STOC submission 1538, Appendix B, Lemma B.6 (printed pp. 34–35). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1538.pdf

import Mathlib
import Definitions.hex_f7.hex_06.Def_BilatMatch_FB
import Definitions.hex_08.hex_d3.Def_BilatMatch_ValphaOn
import Definitions.hex_8f.hex_3f.Def_BilatMatch_bilateral

open MeasureTheory

namespace BilatMatch

/-- Lemma B.6 of the held STOC submission by Liu, Qin and Wang (paper pp. 34–35).
Keep the graph and feasible family fixed and vary the independent probability
laws of the buyers and sellers. A fixed-multiplier guarantee on every finitely
supported choice of those laws extends to all Borel probability laws when the
original first best is finite. The finite-first-best hypothesis is the paper's
standing integrability assumption and makes the use of FB.toReal exact. -/
theorem lemma_B_6 (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (hfin : FB I < ⊤)
    (hdiscrete :
      ∀ (GB : B → Measure ℝ) (GS : S → Measure ℝ),
        (∀ i, IsFiniteSupport (GB i)) → (∀ j, IsFiniteSupport (GS j)) →
          let J : Market B S := { I with buyerLaw := GB, sellerLaw := GS }
          FB J < ⊤ → ((β * (FB J).toReal : ℝ) : EReal) ≤ Valpha J α) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ Valpha I α := by
  sorry

end BilatMatch
