-- Prove2me | Theorems.hex_9e.hex_d2.Thm_AutobidInapprox_and_gadget_composition
-- name    : AutobidInapprox.and_gadget_composition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:55:34.711487+00:00
-- url     : https://prove2.me/theorems/9ed28c42-e253-5c21-9d6d-a1f377dadcad
-- title:
--   Equation (6): negation $\circ$ NAND encodes $m_{u,\sigma}=M\wedge m_{v,\Pi_e(\sigma)}=M$
-- statement:
--   This is the composition step that yields equation (6) in Section 3.3: the edge multiplier $m_{e,\sigma}$ is the negation (Lemma 3.9) of the NAND (Lemma 3.8) of $m_{u,\sigma}$ and $m_{v,\Pi_e(\sigma)}$, so it encodes their conjunction.
--
--   Let $\varepsilon'>0$ and $M>1+6\varepsilon'$. Let $m,m'$ be input multipliers, let $n$ be the multiplier of the NAND output, and let $o$ be the multiplier of the negation gadget fed with $n$. Assume:
--
--   1. (Lemma 3.8) $n\in[1,1+3\varepsilon']$ if $m=m'=M$, and $n=M$ otherwise;
--   2. (Lemma 3.9, applied at slack $3\varepsilon'$, since $n\in[1,1+3\varepsilon']\cup\{M\}$) $o\in[1,1+6\varepsilon']$ if $n=M$, and $o=M$ otherwise.
--
--   Then
--   $$o\in\begin{cases}\{M\}&\text{if } m=M\text{ and } m'=M,\\ [1,1+6\varepsilon']&\text{otherwise,}\end{cases}$$
--   and in particular $o=M\iff(m=M\wedge m'=M)$.
--
--   The paper notes: "Accounting for the error in Lemmas 3.8 and 3.9, it follows that $m_{e,\sigma}\in[1,1+6\varepsilon']\cup\{M\}$". Taking $\varepsilon'=\varepsilon/6$ (i.e. $K=6M|\Sigma|/\varepsilon$) gives (6). The separation $M>1+6\varepsilon'$ ensures the two cases are distinguishable; it holds for the paper's choice $M=(1+\varepsilon)/\delta$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3.3, equation (6) and the paragraph after it (p. 14), combining Lemma 3.8 (p. 13) and Lemma 3.9 (p. 14)

import Mathlib

namespace AutobidInapprox

/-- **Equation (6): conjunction = negation ∘ NAND** (arXiv:2602.09110v1, Section 3.3, p. 14).
Let the input multipliers satisfy `m, m' ∈ [1, 1+ε'] ∪ {M}` with `1 + 6ε' < M`. If the NAND output
`n` obeys Lemma 3.8 (`n ∈ [1, 1+3ε']` when `m = m' = M`, `n = M` otherwise) and the output `o` of
the negation gadget fed with `n` obeys Lemma 3.9 at slack `3ε'` (`o ∈ [1, 1+6ε']` when `n = M`,
`o = M` otherwise), then `o = M` exactly when `m = m' = M`, and `o ∈ [1, 1+6ε']` otherwise.
With `ε' = ε/6` this is (6). -/
theorem and_gadget_composition (ε' M m m' n o : ℝ) (hε : 0 < ε') (hM : 1 + 6 * ε' < M)
    (hnand : (m = M ∧ m' = M → 1 ≤ n ∧ n ≤ 1 + 3 * ε') ∧ (¬ (m = M ∧ m' = M) → n = M))
    (hnot : (n = M → 1 ≤ o ∧ o ≤ 1 + 2 * (3 * ε')) ∧ (n ≠ M → o = M)) :
    (m = M ∧ m' = M → o = M) ∧ (¬ (m = M ∧ m' = M) → 1 ≤ o ∧ o ≤ 1 + 6 * ε') ∧
    (o = M ↔ m = M ∧ m' = M) := by sorry

end AutobidInapprox
