-- Prove2me | Theorems.hex_8c.hex_11.Thm_MFInterchange_lemma_D_4
-- name    : MFInterchange.lemma_D_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:02.392245+00:00
-- url     : https://prove2.me/theorems/8c11b5cb-d3bd-53f3-b196-dfa6585a80bb
-- title:
--   Lemma D.4 — $|\Omega_{n,d}|\le(n+1)^{d-1}$; the one-box-move graph has degree $\le d(d-1)$ and diameter $\le2n$
-- statement:
--   For $d\ge3$, $n\ge2$: (a) $|\Omega_{n,d}|\le(n+1)^{d-1}$; (b) for every $\lambda$ the number of $\mu\ne\lambda$ with $\lambda\sim\mu$ is at most $d(d-1)$; (c) for all $\lambda,\mu$ there are $\ell\le2n$ and $\lambda=\eta_0,\eta_1,\dots,\eta_\ell=\mu$ with $\eta_j\ne\eta_{j+1}$ and $\eta_j\sim\eta_{j+1}$ for all $j<\ell$ (so the legal one-box-move graph is connected). Here $\lambda\sim\mu$ iff $\lambda^-\cap\mu^-\ne\emptyset$.
--
--   Differences from the source:
--   - encoding: a path of legal one-box moves → a finite sequence η : ℕ → Ω_{n,d} with η_0 = λ, η_ℓ = μ and consecutive terms distinct and ∼-related; reason: two distinct diagrams are adjacent in the one-box-move graph iff λ ∼ μ (p. 15)
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma D.4, p. 33

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma D.4** (arXiv:2610.01987v2, p. 33). `|Ω_{n,d}| ≤ (n+1)^{d−1}`; every state has at most
`d(d−1)` neighbours in the one-box-move graph, and any two states are joined by a path of legal
one-box moves of length at most `2n` (so the graph is connected). -/
theorem lemma_D_4 (d n : ℕ) (hd : 3 ≤ d) (hn : 2 ≤ n) :
    Fintype.card (Omega d n) ≤ (n + 1) ^ (d - 1) ∧
    (∀ lam : Omega d n, (neighbors lam).card ≤ d * (d - 1)) ∧
    ∀ lam μ : Omega d n, ∃ (ℓ : ℕ) (η : ℕ → Omega d n), ℓ ≤ 2 * n ∧ η 0 = lam ∧ η ℓ = μ ∧
      ∀ j < ℓ, η j ≠ η (j + 1) ∧ Adj (η j) (η (j + 1)) := by sorry

end MFInterchange
