-- Prove2me | Theorems.hex_97.hex_60.Thm_IndistCorr_lemma_4_4_bosons
-- name    : IndistCorr.lemma_4_4_bosons
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:58.743746+00:00
-- url     : https://prove2.me/theorems/976086e3-a3ad-580d-8071-e32c4aa82375
-- title:
--   Lemma 4.4 (bosons) (corrected: independent $\alpha,\beta$ tuples, $a\in\mathbb C^K$): an $N$-boson state has Slater rank one iff the contractions (72) vanish
-- statement:
--   An $N$-boson pure state ($N\ge2$, single-particle space $H_K$) has Slater rank one if and only if for all $1\le\alpha_1<\dots<\alpha_{K-2}\le K$, $1\le\beta_1<\dots<\beta_{K-2}\le K$ and all $\vec a^{(1)},\dots,\vec a^{(N-2)}\in\mathbb C^K$,
--   $$\sum_{i,j}v_{i_1\dots i_N}a^{(1)}_{i_1}\cdots a^{(N-2)}_{i_{N-2}}\,v_{j_1\dots j_N}a^{(1)}_{j_1}\cdots a^{(N-2)}_{j_{N-2}}\,\varepsilon_{i_{N-1}j_{N-1}\alpha_1\dots\alpha_{K-2}}\,\varepsilon_{i_Nj_N\beta_1\dots\beta_{K-2}}=0.$$
--   (The printed (72) takes $\beta=\alpha$; that version is false at $N=2$.)
--
--   Differences from the source:
--   - correction: (72) with the same tuple α₁…α_{K−2} in both ε → independent tuples α and β; reason: with one tuple only principal 2×2 minors of the contracted matrix are tested; at N = 2 (no vectors a) this is the false Lemma 4.2 (bosons) with N = 2 and v = (1/√18)[[1,1,1],[1,1,−1],[1,−1,1]] (K = 3) is a counterexample; with independent tuples the condition says every contraction by a⁽¹⁾…a⁽ᴺ⁻²⁾ has rank ≤ 1, which is the iteration of Lemma 4.3 (bosons) the page describes (printed form: lemma_4_4_bosons_printed_false; DISPROOF.md). For N ≥ 3 the two conditions are equivalent (DISPROOF.md: unique factorization of the principal minors of the linear family M(a)), so only N = 2 changes
--   - reading: "pure N-boson state" (no normalization printed) → symmetric v with N! Σ|v|² = 1; reason: the norm induced by b†_{i₁}⋯b†_{i_N}|0⟩, the bosonic counterpart of (60); both sides of the criteria are scale invariant
--   - encoding: Definition 4.1: in some basis |v⟩ = (1/√N) b†₁⋯b†₁|0⟩ → IsBosSlaterRankOne: transformTensor U v = c • bosProductTensor for a unitary U and c ≠ 0; reason: the definition fixes the form of the state; the printed prefactor 1/√N normalizes only for N = 2 (the norm of b†₁ᴺ|0⟩ is √N!), and the criteria apply it to unnormalized R_|a⟩|v⟩
--   - correction: "∀ a¹, …, a^{N−2} ∈ ℂ^{2K}" → a⁽ᵗ⁾ ∈ ℂ^K; reason: typo: the bosonic single-particle space of Section 4.4 is K-dimensional (sums in (72) run to K)
--   - encoding: (72) for K ≥ 2 (K − 2 indices α); N = m + 2 → K : ℕ arbitrary, K − 2 truncated (ε = 0 when the index count differs from K); reason: for K ≤ 1 every nonzero symmetric tensor has Slater rank one and the Lean condition is vacuous, so the extra instances are true
--   - encoding: single-particle labels 1, …, n → Fin n labels 0, …, n−1; ε = levi; reason: Lean convention; same instances
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Lemma 4.4 (bosons), p. 25 (PDF 25)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Lemma 4.4 (bosons)** (arXiv:quant-ph/0203060v1, p. 25; corrected: independent `α, β`; `a ∈ ℂ^K`). An
`N`-boson pure state (`N = m + 2 ≥ 2`, single-particle space `H_K`) has Slater rank one if and only
if for all `α₁ < … < α_{K−2}`, `β₁ < … < β_{K−2}` and all `a⁽¹⁾, …, a⁽ᴺ⁻²⁾ ∈ ℂ^K`,
`Σ_{i,j} v_{i₁…i_N} a⁽¹⁾_{i₁}⋯a⁽ᴺ⁻²⁾_{i_{N−2}} v_{j₁…j_N} a⁽¹⁾_{j₁}⋯a⁽ᴺ⁻²⁾_{j_{N−2}}
ε_{i_{N−1}j_{N−1}α₁…α_{K−2}} ε_{i_N j_N β₁…β_{K−2}} = 0` (printed (72): `β = α`, false at
`N = 2`; see `lemma_4_4_bosons_printed_false`). -/
theorem lemma_4_4_bosons (K m : ℕ) (v : (Fin (m + 2) → Fin K) → ℂ) (hv : IsBosStateN v) :
    IsBosSlaterRankOne v ↔ ∀ α β : Fin (K - 2) → Fin K, StrictMono α → StrictMono β →
      ∀ a : Fin m → Fin K → ℂ,
        ∑ i : Fin (m + 2) → Fin K, ∑ j : Fin (m + 2) → Fin K,
          v i * (∏ t : Fin m, a t (i (Fin.castAdd 2 t))) *
            v j * (∏ t : Fin m, a t (j (Fin.castAdd 2 t))) *
            (levi (Fin.append ![i (Fin.natAdd m 0), j (Fin.natAdd m 0)] α) : ℂ) *
            (levi (Fin.append ![i (Fin.natAdd m 1), j (Fin.natAdd m 1)] β) : ℂ) = 0 := by sorry

end IndistCorr
