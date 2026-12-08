-- Prove2me | Theorems.hex_c6.hex_dc.Thm_AHU_Hierarchy_theorem_11_2
-- name    : AHU.Hierarchy.theorem_11_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:07.771489+00:00
-- url     : https://prove2.me/theorems/c6dc517b-d513-5109-84d7-97cbe8636f54
-- title:
--   Theorem 11.2: deciding whether a semiextended regular expression denotes all strings needs space and time c′c^√(n/log n) infinitely often
-- statement:
--   Any algorithm to determine whether a semiextended regular expression (encoded as in Lemma 10.3) denotes all strings over its alphabet is at least of space (and hence time) complexity $c'c^{\sqrt{n/\log n}}$ for some constants $c'>0$, $c>1$, and an infinity of values of $n$.
--
--   Differences from the source:
--   - reading: 'an encoding similar to that in Lemma 10.3' (footnote, p. 417): +, *, ∅, ε and parentheses denote themselves, the ith alphabet symbol is #w# with w decimal (p. 398) → AHU.Hierarchy.ERegex.encode: symbols are natural numbers written #decimal#, every composite expression fully parenthesized ((R+S), (RS), (R*), (R∩S), (¬R)), the alphabet of an expression is the set of symbols occurring in it; reason: the book leaves parenthesization and the alphabet of an encoded expression implicit; full parenthesization makes the code injective, and the expressions built in the proofs mention every symbol of their alphabet
--   - generalization: any algorithm to determine whether a semiextended regular expression denotes all strings over its alphabet → any multitape DTM over Γ that, on the code of every semiextended expression R, accepts iff R denotes all strings over its alphabet; nothing is required on other inputs and no halting is required; reason: every algorithm (DTM) deciding the problem satisfies the hypothesis, so the Lean statement specializes to the book's
--   - encoding: space (time) complexity: the maximum over inputs of length n of the cells scanned (moves made), undefined if a head moves indefinitely right (does not halt) (pp. 30–31); log is base 2 (p. 3) → NDTM.spaceComplexity / NDTM.timeComplexity in ℕ∞ (⊤ where undefined), compared with ENNReal.ofReal (c′ * c ^ √(n / logb 2 n)); reason: Lean convention; same instances (an undefined complexity is at least every bound)
--   - reading: 'at least of space (and hence time) complexity c′c^{√(n/log n)} for some constants … and an infinity of values of n' → two conclusions, one for space and one for time, each with its own constants c′ > 0, c > 1 and infinitely many n (∀ N, ∃ n ≥ N); reason: 'and hence time' is a second conclusion; time ≥ space − 1 changes the constant c′
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 11.2, pp. 417–418

import Mathlib
import Definitions.hex_ac.hex_7e.Def_AHU_Hierarchy_NDTM
import Definitions.hex_fd.hex_33.Def_AHU_Hierarchy_ERegex_encode

/-!
Theorem 11.2 — Aho, Hopcroft & Ullman, *The Design and Analysis of Computer Algorithms* (1974),
pp. 417–418.

"Any algorithm to determine whether a semiextended regular expression† denotes all strings over
its alphabet is at least of space (and hence time) complexity `c′c^{√(n/log n)}` for some constants
`c′ > 0`, `c > 1`, and an infinity of values of `n`."  († An encoding similar to that in
Lemma 10.3 is assumed.)

An algorithm is a multitape DTM over the encoding alphabet `Γ` (`Sym`) which, on the encoding of
every semiextended expression `R`, accepts exactly when `R` denotes all strings over its alphabet
(no condition on other inputs).  `n` is the input length, space and time complexity are the
worst case over inputs of length `n` (§1.6, pp. 30–31), `log` is base 2.  Both the space and the
time clause are stated, each with its own constants.
-/

namespace AHU.Hierarchy

open scoped ENNReal

/-- **Theorem 11.2** (pp. 417–418). -/
theorem theorem_11_2 (M : NDTM Sym) (hdet : M.IsDeterministic)
    (hdec : ∀ R : ERegex ℕ, R.IsSemiextended → (M.Accepts R.encode ↔ R.IsUniversal)) :
    (∃ c' c : ℝ, 0 < c' ∧ 1 < c ∧ ∀ N : ℕ, ∃ n ≥ N,
      ENNReal.ofReal (c' * c ^ Real.sqrt ((n : ℝ) / Real.logb 2 n)) ≤
        ((M.spaceComplexity n : ℕ∞) : ℝ≥0∞)) ∧
    (∃ c' c : ℝ, 0 < c' ∧ 1 < c ∧ ∀ N : ℕ, ∃ n ≥ N,
      ENNReal.ofReal (c' * c ^ Real.sqrt ((n : ℝ) / Real.logb 2 n)) ≤
        ((M.timeComplexity n : ℕ∞) : ℝ≥0∞)) := by sorry

end AHU.Hierarchy
