-- Prove2me | Theorems.hex_72.hex_e6.Thm_IOM_proposition_1
-- name    : IOM.proposition_1
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T11:55:54.196837+00:00
-- url     : https://prove2.me/theorems/72e6cdd9-b7ab-50a7-a215-2aa3f1080e12
-- title:
--   Proposition 1 — the recursion for A_ℓ
-- statement:
--   Let $\ell \ge 1$, and let $s_0, \ldots, s_\ell$ and $t_1, \ldots, t_\ell$ be natural numbers with $s_1, \ldots, s_{\ell-1} \ge 1$ and $t_1, \ldots, t_\ell \ge 1$. Let $v = (s_\ell + \cdots + s_1 + s_0) + (t_\ell + \cdots + t_1)$, and let $r \le 2^v - 1$ have the $v$-bit representation $\mathsf{str}_v(r) = 0^{s_\ell} 1^{t_\ell} \cdots 0^{s_1} 1^{t_1} 0^{s_0}$. Let $A_\ell$ be the number of distinct strings $\mathsf{str}_v(\mathsf{int}(Y) + r \bmod 2^v) \oplus Y$ with $Y \in \{0,1\}^v$. Define $A_0 = 1$, $B_0 = 0$, and for $j \ge 1$, $B_j = t_j A_{j-1} + B_{j-1}$ and $A_j = s_j B_j + A_{j-1}$. Then
--   $$A_\ell = \begin{cases} t_\ell A_{\ell-1} + B_{\ell-1} & \text{if } s_\ell = 0, \\ s_\ell B_\ell + A_{\ell-1} & \text{if } s_\ell \ge 1. \end{cases}$$
--
--   **Formalization note.** The proposition's $A_\ell$ (the count) and the recursion's $A_j$ (for $j \le \ell - 1$) share a letter; the statement keeps the count separate and computes $A_j$, $B_j$ by the recursion, which it applies for all $j$ (only $j \le \ell - 1$ for $A_j$ and $j \le \ell$ for $B_j$ are used).
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 9, Proposition 1

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem proposition_1 (r ℓ v : ℕ) (s t : ℕ → ℕ) (hℓ : 1 ≤ ℓ)
    (hs : ∀ j, 1 ≤ j → j ≤ ℓ - 1 → 1 ≤ s j) (ht : ∀ j, 1 ≤ j → j ≤ ℓ → 1 ≤ t j)
    (hv : v = ∑ j ∈ Finset.range (ℓ + 1), s j + ∑ j ∈ Finset.Icc 1 ℓ, t j)
    (hr : r ≤ 2 ^ v - 1) (hstr : str v r = runWord ℓ s t) :
    carrySetCard v r =
      if s ℓ = 0 then t ℓ * (propOneAB s t (ℓ - 1)).1 + (propOneAB s t (ℓ - 1)).2
      else s ℓ * (propOneAB s t ℓ).2 + (propOneAB s t (ℓ - 1)).1 := by sorry

end IOM
