-- Prove2me | Theorems.hex_ae.hex_f7.Thm_DynApproxIdx_Main_two_phase_rebuilding
-- name    : DynApproxIdx.Main.two_phase_rebuilding
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T11:53:30.358121+00:00
-- url     : https://prove2.me/theorems/aef740b5-3f07-5828-ba74-670693443a85
-- title:
--   Two-phase rebuilding for a dynamic text index with live and background failure events
-- statement:
--   Suppose bounded-lifetime text indexes are available at all scales with fixed complexity exponents and any requested failure exponent, as specified by the fixed-scale index contract. For each requested exponent $b>0$, background rebuilding yields an unrestricted word-RAM program. Its exponential base and polylogarithmic exponent can be fixed before $b$. On every tape, each completed query is correct.
--
--   For any operation, including initialization, put $n=\max(|T|,2^k)$ for the text it meets. There are scales $s,t$ for the live and rebuilding instances, and exceptional events $A,B$ on the external random tape, such that
--   $$\max(2^k,4n/9)\le s,t\le 2n,\qquad \Pr[A]\le s^{-b},\qquad \Pr[B]\le t^{-b}.$$
--   Outside $A\cup B$ the operation meets both the time and space budgets of Theorem 1.1 at size $n$. An unused instance can be represented by an empty event.
--
--   This is the scheduling part of the proof of Lemma 3.4 specialized to text indexing. While one instance serves queries, a second one loads a snapshot and replays incoming edits. A phase lasts $\lceil s/8\rceil$ operations; the initial instance is built with padding when the text is empty. The two events may be dependent.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Lemma 3.4, p. 14 (PDF 16), §3.2, pp. 15–16, and Appendix A, pp. 56–57 (PDF 58–59), especially Length and history and Time and success probability.

import Definitions.hex_a4.hex_58.Def_DynApproxIdx_Main_RestrictedIndex

namespace DynApproxIdx.Main

theorem two_phase_rebuilding (c₀ : ℝ) (e₀ : ℕ) (hc₀ : 1 < c₀)
    (hfixed : ∀ b : ℝ, 0 < b →
      ∃ (R : DynBrooks.Program) (K : ℝ) (d : ℕ), RestrictedIndex c₀ e₀ b R K d) :
    ∃ c : ℝ, 1 < c ∧ ∃ e : ℕ, ∀ b : ℝ, 0 < b →
      ∃ (P : DynBrooks.Program) (C : ℝ) (cw : ℕ),
        ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ w : ℕ, cw * widthReq k σ ≤ w →
          (∀ ω : ℕ → BitVec w, QueriesCorrect P ω k σ) ∧
          ∀ j : ℕ, j ≤ σ.length →
            let phaseScale := fun u : ℕ =>
              2 ^ k ≤ u ∧ 4 * nAt k σ j ≤ 9 * u ∧ u ≤ 2 * nAt k σ j
            ∃ (s t : ℕ) (A B : Set (ℕ → BitVec w)),
              phaseScale s ∧ phaseScale t ∧
              {ω | ¬ OpWithin c e C P ω k σ j} ⊆ A ∪ B ∧
              DynBrooks.coinMeasure w A ≤ ENNReal.ofReal ((s : ℝ) ^ (-b)) ∧
              DynBrooks.coinMeasure w B ≤ ENNReal.ofReal ((t : ℝ) ^ (-b)) := by sorry

end DynApproxIdx.Main
