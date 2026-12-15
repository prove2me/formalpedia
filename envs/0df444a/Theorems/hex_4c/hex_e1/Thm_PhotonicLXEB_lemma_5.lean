-- Prove2me | Theorems.hex_4c.hex_e1.Thm_PhotonicLXEB_lemma_5
-- name    : PhotonicLXEB.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:50.379503+00:00
-- url     : https://prove2.me/theorems/4ce107ca-04b3-5d20-850e-36b834352c76
-- title:
--   Lemma 5: $\mathrm{AC}(m_n,n)\to1+\alpha$ when $m_n/n\to\alpha\in[0,\infty)$
-- statement:
--   Let $(m_n)_{n\ge1}$ be positive integers with $m_n/n\to\alpha\in[0,\infty)$. Then $\mathrm{AC}(m_n,n)\to1+\alpha$, where $\mathrm{AC}(m,n)$ is the closed form $\binom{n+m-1}{n}\cdot(39)$ of Eqs. (D45)–(D46) (`acClosedBS`), which equals $|\mathcal S_{m,n}|\mathrm{LXE}^{(n)}_{\mathrm{ref}}(|\mathbf n_0\rangle\langle\mathbf n_0|)$ whenever $n\le m$ (Proposition 3).
--
--   Differences from the source:
--   - reading: AC(m_n, n) for every sequence with m_n/n → α ∈ [0, ∞) → the closed form acClosedBS(m_n, n) = C(n + m_n − 1, n) · (39); reason: for α < 1 eventually m_n < n and the collision-free state does not exist; the proof works with the closed form (D45)–(D46), which equals AC(m, n) for n ≤ m by Proposition 3
--   - encoding: sequence (m_n)_{n≥1} → mseq : ℕ → ℕ with 1 ≤ mseq n for n ≥ 1; reason: the value at n = 0 does not affect the limit
-- source:
--   arXiv:2604.15258v2, Lemma 5, p. 41

import Mathlib
import Definitions.hex_33.hex_04.Def_PhotonicLXEB_acClosedBS

open Filter Topology

namespace PhotonicLXEB

/-- **Lemma 5**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Lemma 5,
Eqs. (D44)–(D46), p. 41. Let `(m_n)_{n≥1}` be positive integers with `m_n/n → α ∈ [0, ∞)`. Then
`AC(m_n, n) → 1 + α`, where `AC(m, n)` is read through its closed form
`C(n + m − 1, n) · (39)` (`acClosedBS`, Eqs. (D45)–(D46)), which equals `AC(m, n)` for `n ≤ m`
(Proposition 3) and is the expression the proof uses when `m_n < n`. -/
theorem lemma_5 (mseq : ℕ → ℕ) (hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ mseq n) (α : ℝ) (hα : 0 ≤ α)
    (hlim : Tendsto (fun n : ℕ => (mseq n : ℝ) / n) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ => acClosedBS (mseq n) n) atTop (𝓝 (1 + α)) := by sorry

end PhotonicLXEB
