-- Prove2me | Theorems.hex_56.hex_d4.Thm_IndistCorr_lemma_4_6_fermions
-- name    : IndistCorr.lemma_4_6_fermions
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:24.918099+00:00
-- url     : https://prove2.me/theorems/56d4a8dd-4cc0-5e7d-8fbe-68fe5297826e
-- title:
--   Lemma 4.6 (fermions): an $N$-fermion state has Slater rank one iff the contractions (64) vanish for all $\alpha$ and all $a^1,\dots,a^{N-2}$
-- statement:
--   A pure $N$-fermion state ($N\ge2$, single-particle space $H_{2K}$) has Slater rank one if and only if for all $1\le\alpha_1<\dots<\alpha_{2(K-2)}\le2K$ and all $\vec a^1,\dots,\vec a^{N-2}\in\mathbb C^{2K}$,
--   $$\sum_{i,j}w_{i_1\dots i_N}a^1_{i_1}\cdots a^{N-2}_{i_{N-2}}\,w_{j_1\dots j_N}a^1_{j_1}\cdots a^{N-2}_{j_{N-2}}\,\varepsilon_{i_{N-1}i_Nj_{N-1}j_N\alpha_1\dots\alpha_{2(K-2)}}=0.\qquad(64)$$
--
--   Differences from the source:
--   - encoding: single-particle labels 1, …, n → Fin n labels 0, …, n−1; ε = levi; reason: Lean convention; same instances
--   - encoding: Slater rank one: in some basis |w⟩ = f†₁⋯f†_N|0⟩ ((53), (61)) → IsFermSlaterRankOne: transformTensor U w = c • slaterDetTensor for a unitary U and c ≠ 0; reason: the nonzero multiple makes the notion apply to the unnormalized R_|a⟩|w⟩; for normalized states it is a phase, absorbed by U
--   - encoding: N-fermion state, N ≥ 2; (64) for K ≥ 2 → N = m + 2; K : ℕ arbitrary with K − 2 truncated (ε = 0 when the index count differs from 2K); reason: for K ≤ 1 and N ≥ 3 there are no states, and for K = 1, N = 2 every two-fermion state has Slater rank one and the Lean condition is vacuous, so the extra instances are true and add nothing
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Lemma 4.6 (fermions), p. 23 (PDF 23)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Lemma 4.6 (fermions)** (arXiv:quant-ph/0203060v1, p. 23). A pure `N`-fermion state
(`N = m + 2 ≥ 2`, single-particle space `H_{2K}`) has Slater rank one if and only if for all
`α₁ < … < α_{2(K−2)}` and all `a¹, …, a^{N−2} ∈ ℂ^{2K}`,
`Σ_{i,j} w_{i₁…i_N} a¹_{i₁}⋯a^{N−2}_{i_{N−2}} w_{j₁…j_N} a¹_{j₁}⋯a^{N−2}_{j_{N−2}}
ε_{i_{N−1}i_N j_{N−1}j_N α₁…α_{2(K−2)}} = 0` (64). -/
theorem lemma_4_6_fermions (K m : ℕ) (w : (Fin (m + 2) → Fin (2 * K)) → ℂ)
    (hw : IsFermStateN w) :
    IsFermSlaterRankOne w ↔ ∀ α : Fin (2 * (K - 2)) → Fin (2 * K), StrictMono α →
      ∀ a : Fin m → Fin (2 * K) → ℂ,
        ∑ i : Fin (m + 2) → Fin (2 * K), ∑ j : Fin (m + 2) → Fin (2 * K),
          w i * (∏ t : Fin m, a t (i (Fin.castAdd 2 t))) *
            w j * (∏ t : Fin m, a t (j (Fin.castAdd 2 t))) *
            (levi (Fin.append ![i (Fin.natAdd m 0), i (Fin.natAdd m 1),
              j (Fin.natAdd m 0), j (Fin.natAdd m 1)] α) : ℂ) = 0 := by sorry

end IndistCorr
