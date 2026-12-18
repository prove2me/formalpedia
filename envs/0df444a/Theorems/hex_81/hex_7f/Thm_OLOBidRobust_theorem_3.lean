-- Prove2me | Theorems.hex_81.hex_7f.Thm_OLOBidRobust_theorem_3
-- name    : OLOBidRobust.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:46.330549+00:00
-- url     : https://prove2.me/theorems/817f0d43-03a0-557a-96fc-49b196786b94
-- title:
--   Theorem 3 — Example 1: negative regret ≤ −cT yet revenue ≥ Myer(F)·T + cT (T ≥ 2); −9T/1000 and T/64 for even T
-- statement:
--   Theorem 3. There is an instance where an algorithm has negative regret but is not strategically robust: on Example 1 (bids $0,1/8,1/4$; $F(x)=0$ for $x\le1/8$, $1-1/(8x)$ for $1/8<x<3/4$, $1/3+2x/3$ for $x\ge3/4$), with the non-increasing competing bids $h_t=1/4$ for $t\le T/2$ and $1/8$ for $t>T/2$ and the strategies $A_t=s_t$ of the proof ($s_t(v)=0$ for $v\le1/4$, $1/4$ for $v>1/4$ when $t\le T/2$; $s_t(v)=1/8$ for $v\le1/2$, $1/4$ for $v>1/2$ when $t>T/2$): the distribution is absolutely continuous on $[0,1]$ with CDF $F$, the strategies are non-decreasing and left-continuous, $\mathrm{Myer}(F)=1/8$; there is $c>0$ with $\mathrm{Regret}(A\mid F)\le-cT$ and $\sum_t\mathbb E[\mathrm{Rev}(A_t,h_t)]\ge\mathrm{Myer}(F)\,T+cT$ for every $T\ge2$; and for every even $T\ge2$, $\mathrm{Regret}(A\mid F)\le-9T/1000$ and $\sum_t\mathbb E[\mathrm{Rev}(A_t,h_t)]\ge\mathrm{Myer}(F)\,T+T/64$.
--
--   Differences from the source:
--   - reading: ∃ F, decreasing {h_t}, A with Regret(A | F) = −Ω(T) and ∑_t E[Rev(A_t, h_t)] ≥ Myer(F)·T + Ω(T) → the explicit instance of Example 1 and the proof (exMu, exSeq, exStrat), with ∃ c > 0 such that Regret ≤ −cT and revenue ≥ Myer·T + cT for every T ≥ 2, plus the proof's constants −9T/1000 and T/64 for even T; reason: the source proves the theorem on this instance; T = 1 is excluded because the first half is then empty and the regret is positive
--   - reading: the instance's properties stated in the text (Myer(F) = 1/8, density f = F', decreasing h_t, s_t non-decreasing and left-continuous, pp. 23-24) → conclusion clauses: IsProbabilityMeasure, exMu([0,1]) = 1, exMu ≪ volume, cdf exMu = exF on [0,1], Antitone bids, IsMonoLC, Myer = 1/8; reason: they make the existential witness the paper's instance
--   - encoding: Example 1's distribution with CDF F → exMu = Lebesgue measure with density f (0 outside [0,1]); reason: the paper gives f = F'; the conclusion asserts cdf exMu = F on [0,1]
--   - encoding: deterministic competing bids h_t → the point mass exSeqLaw T on the sequence exSeq T; reason: the sequence-distribution model of E
--   - encoding: Regret (2): max over all strategies s(·) → supremum over all measurable s : ℝ → Fin (K+1); reason: the expected utility of a strategy is only defined for measurable ones; utilities are bounded, so the supremum is finite
--   - encoding: Myer(F) = max_{r ∈ [0,1]} r(1 − F(r)) (p. 6) → Myer F = sSup {r(1 − F r) | r ∈ [0,1]}; reason: the set is nonempty and bounded; the supremum is the maximum whenever F is continuous (the source's standing assumption), and it is what the proof of Theorem 2 needs for distributions with atoms
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Theorem 3, p. 10 (PDF 12); Example 1 and proof, Appendix B, pp. 23-25 (PDF 25-27)

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model
import Definitions.hex_9e.hex_b6.Def_OLOBidRobust_Example

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

namespace OLOBidRobust

/-- Theorem 3, arXiv:2602.12253v2, p. 10 (PDF 12), on the instance of Example 1 and the proof in
Appendix B (pp. 23-25). Bids `0, 1/8, 1/4` (`K = 2`, `ε = 1/8`); `exMu` is an absolutely continuous
probability distribution on `[0, 1]` whose CDF is Example 1's `F`; the competing bids
`h_t = 1/4` (`t ≤ T/2`), `1/8` (`t > T/2`) are non-increasing; the strategies `s_t` of the proof are
non-decreasing and left-continuous; `Myer(F) = 1/8`. The algorithm `A_t = s_t` has negative regret
`Regret(A | F) ≤ −c T` but revenue `∑_t E[Rev(A_t, h_t)] ≥ Myer(F) T + c T` for some `c > 0` and
every `T ≥ 2`; for even `T` the proof's constants hold: `Regret(A | F) ≤ −9T/1000` and
`∑_t E[Rev(A_t, h_t)] ≥ Myer(F) T + T/64`. -/
theorem theorem_3 :
    IsProbabilityMeasure exMu ∧ exMu (Icc 0 1) = 1 ∧ exMu ≪ volume ∧
    (∀ x ∈ Icc (0 : ℝ) 1, cdf exMu x = exF x) ∧
    (∀ T : ℕ, Antitone (fun t : Fin T => bid (1 / 8) (exSeq T t))) ∧
    (∀ (T : ℕ) (t : Fin T), IsMonoLC (1 / 8) (exStrat T t)) ∧
    Myer (cdf exMu) = 1 / 8 ∧
    (∃ c : ℝ, 0 < c ∧ ∀ T : ℕ, 2 ≤ T →
      Regret exMu (1 / 8) (exSeqLaw T) (fun t _ => exStrat T t) ≤ -c * T ∧
      Myer (cdf exMu) * T + c * T ≤ totalRev exMu (1 / 8) (exSeqLaw T) (fun t _ => exStrat T t)) ∧
    (∀ T : ℕ, 2 ≤ T → Even T →
      Regret exMu (1 / 8) (exSeqLaw T) (fun t _ => exStrat T t) ≤ -(9 / 1000) * T ∧
      Myer (cdf exMu) * T + T / 64 ≤
        totalRev exMu (1 / 8) (exSeqLaw T) (fun t _ => exStrat T t)) := by sorry

end OLOBidRobust
