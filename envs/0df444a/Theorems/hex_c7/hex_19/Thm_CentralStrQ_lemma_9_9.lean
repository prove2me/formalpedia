-- Prove2me | Theorems.hex_c7.hex_19.Thm_CentralStrQ_lemma_9_9
-- name    : CentralStrQ.lemma_9_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:37.883881+00:00
-- url     : https://prove2.me/theorems/c719779e-48b1-5568-a519-785af413785a
-- title:
--   Lemma 9.9 — LCP at the first suffix with prefix $Yc$
-- statement:
--   Let $T\in\Sigma^n$ be a text over a linearly ordered alphabet such that the last symbol $T[n]$ does not occur in $T[1\,.\,.\,n)$. Let $Y\in\Sigma^*$ and $c\in\Sigma$ be such that $Yc$ occurs in $T$. Recall that $\mathrm{RangeBeg}(X,T)$ is the number of suffixes of $T$ that are lexicographically smaller than $X$ (Definition 3.1) and $\mathrm{LCP}_T$ is the LCP array (Definition 3.13), so that for a string $X$ occurring in $T$ the value $\mathrm{LCP}_T[\mathrm{RangeBeg}(X,T)+1]$ is the length of the longest common prefix of the smallest suffix with prefix $X$ and its lexicographic predecessor (zero if there is none). Then:
--
--   - if there is no symbol $c'<c$ such that $Yc'$ occurs in $T$, then $\mathrm{LCP}_T[\mathrm{RangeBeg}(Yc,T)+1]=\mathrm{LCP}_T[\mathrm{RangeBeg}(Y,T)+1]$;
--   - otherwise, $\mathrm{LCP}_T[\mathrm{RangeBeg}(Yc,T)+1]=|Y|$.
--
--   This relation lets Proposition 9.10 tabulate the values $\mathrm{LCP}_T[\mathrm{RangeBeg}(X,T)+1]$ for all short strings $X$ by extending them one symbol at a time.
--
--   Differences from the source:
--   - encoding: "$X$ occurs in $T$" → $X$ is a contiguous factor (infix) of $T$; "$T[n]$ does not occur in $T[1\,.\,.\,n)$" → $T[i]\ne T[n]$ for all $i\in[1\,.\,.\,n)$; reason: literal
--   - encoding: strings in $\Sigma^n$ with 1-based positions → lists over a linearly ordered type, 1-based access; reason: a Lean convention; same instances
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 9.9, p.165 (PDF p.166)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings

set_option autoImplicit false

namespace CentralStrQ

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 9.9, p.165 (PDF p.166): "Let T ∈ Σⁿ be a text such that T[n] does not occur in T[1..n), and let Y ∈ Σ* and c ∈ Σ be such
that Yc occurs in T. If no symbol c′ ∈ Σ with c′ < c is such that Yc′ occurs in T, then
LCP_T[RangeBeg(Yc, T) + 1] = LCP_T[RangeBeg(Y, T) + 1]. Otherwise, LCP_T[RangeBeg(Yc, T) + 1] = |Y|
(Definitions 3.1 and 3.13)."

**Formalization Note.** Positions are 1-based; "T[n] does not occur in T[1..n)" says
`T[i] ≠ T[n]` for every `i ∈ [1..n)`. "X occurs in T" is `X <:+: T` (X is a contiguous factor of T). -/
theorem lemma_9_9 {α : Type} [LinearOrder α] (T : List α)
    (hT : ∀ i ∈ Finset.Ico 1 T.length, T[i - 1]? ≠ T[T.length - 1]?) (Y : List α) (c : α)
    (hYc : Y ++ [c] <:+: T) :
    ((¬ ∃ c' < c, Y ++ [c'] <:+: T) →
        LCP T (rangeBeg (Y ++ [c]) T + 1) = LCP T (rangeBeg Y T + 1)) ∧
      ((∃ c' < c, Y ++ [c'] <:+: T) → LCP T (rangeBeg (Y ++ [c]) T + 1) = Y.length) := by sorry

end CentralStrQ
