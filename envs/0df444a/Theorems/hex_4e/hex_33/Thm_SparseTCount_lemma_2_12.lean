-- Prove2me | Theorems.hex_4e.hex_33.Thm_SparseTCount_lemma_2_12
-- name    : SparseTCount.lemma_2_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:52.692506+00:00
-- url     : https://prove2.me/theorems/4e337414-a9ef-5798-8517-549241d0958e
-- title:
--   Lemma 2.12 — a family of $2^{\Omega(sm)}$ functions $S\to\{0,1\}^m$ at Hamming distance $\ge s/4$
-- statement:
--   There is an absolute constant $c>0$ with the following property. For every finite set $S$ of size $s$ and every integer $m\ge1$ there is a family $\mathcal C$ of functions $S\to\{0,1\}^m$ such that any two distinct members differ on at least $s/4$ points of $S$,
--   $$d_H(f,g)=|\{t\in S: f(t)\neq g(t)\}|\ \ge\ \frac s4\qquad(f\neq g\in\mathcal C),$$
--   and
--   $$\log_2|\mathcal C|\ \ge\ c\,s\,m .$$
--
--   This Gilbert–Varshamov-type code supplies the hard data tables of the QROM and block-encoding lower bounds.
--
--   Differences from the source:
--   - encoding: a finite set S of size s; functions S → {0,1}^m → a finite type S with Fintype.card S = s; functions S → (Fin m → Bool); Hamming distance hammingDist; reason: notation only
--   - reading: log₂|C| = Ω(sm) → ∃ c > 0 absolute, quantified before S and m, with c·s·m ≤ log₂|C|; reason: the paper's Ω is an absolute constant (the proof gives c ≈ 0.18)
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Lemma 2.12, p. 13

import Mathlib

namespace SparseTCount

/-- Lemma 2.12 (arXiv:2607.28260v2, p. 13). There is an absolute constant `c > 0` such that for
every finite set `S` of size `s` and every integer `m ≥ 1` there is a family `𝒞` of functions
`S → {0,1}^m` with pairwise Hamming distance at least `s/4` and `log₂ |𝒞| ≥ c s m`. -/
theorem lemma_2_12 :
    ∃ c : ℝ, 0 < c ∧
      ∀ (S : Type) [Fintype S] [DecidableEq S] (m : ℕ), 1 ≤ m →
        ∃ 𝒞 : Finset (S → Fin m → Bool),
          (∀ f ∈ 𝒞, ∀ g ∈ 𝒞, f ≠ g → (Fintype.card S : ℝ) / 4 ≤ hammingDist f g) ∧
          c * (Fintype.card S : ℝ) * m ≤ Real.logb 2 𝒞.card := by sorry

end SparseTCount
