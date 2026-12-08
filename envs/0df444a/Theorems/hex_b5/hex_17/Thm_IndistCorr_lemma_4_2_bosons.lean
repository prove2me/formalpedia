-- Prove2me | Theorems.hex_b5.hex_17.Thm_IndistCorr_lemma_4_2_bosons
-- name    : IndistCorr.lemma_4_2_bosons
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:42.37148+00:00
-- url     : https://prove2.me/theorems/b517e749-bcec-5b7a-989f-f63b560f8034
-- title:
--   Lemma 4.2 (bosons) (corrected: independent $\alpha,\beta$ tuples): a two-boson state in $S(H_K\otimes H_K)$ has Slater rank $<N$ iff all contractions vanish
-- statement:
--   Let $|v\rangle$ be a two-boson state in $S(H_K\otimes H_K)$. Then $|v\rangle$ has Slater rank $<N$ ($1\le N\le K$) if and only if for all $1\le\alpha_1<\dots<\alpha_{K-N}\le K$ and $1\le\beta_1<\dots<\beta_{K-N}\le K$,
--   $$\sum_{i_1,\dots,i_{2N}=1}^Kv_{i_1i_2}v_{i_3i_4}\cdots v_{i_{2N-1}i_{2N}}\,\varepsilon_{i_1i_3\dots i_{2N-1}\alpha_1\dots\alpha_{K-N}}\,\varepsilon_{i_2i_4\dots i_{2N}\beta_1\dots\beta_{K-N}}=0.$$
--   (The printed (68) takes $\beta=\alpha$; that version is false.)
--
--   Differences from the source:
--   - correction: (68) with the same tuple α₁…α_{K−N} in both ε → independent tuples α and β; reason: with one tuple the sum is N! times a principal N×N minor, and principal minors do not detect rank: at K = 3, N = 2 this is Lemma 4.1 (bosons) and v = (1/√18)[[1,1,1],[1,1,−1],[1,−1,1]] is a counterexample; independent tuples give all N×N minors (printed form: lemma_4_2_bosons_printed_false; DISPROOF.md)
--   - correction: "A(H_K ⊗ H_k)", "1 ≤ α₁ < α_{K−N} ≤ K", "ε_{… α₁α_{K−N}}" → S(H_K⊗H_K), 1 ≤ α₁ < … < α_{K−N} ≤ K, ε_{… α₁…α_{K−N}}; reason: notation typos: the lemma is about two-boson (symmetric) states and is "the bosonic equivalent to lemma 4.2" (fermions), whose index tuple is α₁ < … < α_{2(K−N)}
--   - reading: range of N not printed → 1 ≤ N ≤ K; reason: bosonic Slater ranks lie in 1..K and (68) needs K − N ≥ 0 indices
--   - encoding: single-particle labels 1, …, n → Fin n labels 0, …, n−1; ε = levi; reason: Lean convention; same instances
--   - encoding: bosonic Slater rank = number of nonzero entries of (9) → rank(v); reason: (9) has rank r and v ↦ UvUᵀ preserves rank
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Lemma 4.2 (bosons), p. 24 (PDF 24)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Lemma 4.2 (bosons)** (arXiv:quant-ph/0203060v1, p. 24; corrected: independent `α, β`). A two-boson
state `|v⟩ ∈ S(H_K⊗H_K)` has Slater rank `< N` (`1 ≤ N ≤ K`) if and only if for all
`α₁ < … < α_{K−N}` and `β₁ < … < β_{K−N}`,
`Σ_{i₁…i_{2N}} v_{i₁i₂}⋯v_{i_{2N−1}i_{2N}} ε_{i₁i₃…i_{2N−1}α₁…α_{K−N}} ε_{i₂i₄…i_{2N}β₁…β_{K−N}} = 0`
(printed (68): `β = α`, which is false; see `lemma_4_2_bosons_printed_false`). -/
theorem lemma_4_2_bosons (K N : ℕ) (hN : 1 ≤ N) (hNK : N ≤ K)
    (v : Matrix (Fin K) (Fin K) ℂ) (hv : IsBosState2 v) :
    bosSlaterRank v < N ↔ ∀ α β : Fin (K - N) → Fin K, StrictMono α → StrictMono β →
      ∑ i : Fin (2 * N) → Fin K, pairProd v i * (levi (Fin.append (oddIdx i) α) : ℂ) *
        (levi (Fin.append (evenIdx i) β) : ℂ) = 0 := by sorry

end IndistCorr
