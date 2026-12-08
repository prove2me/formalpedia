-- Prove2me | Theorems.hex_b1.hex_8b.Thm_SampMinEnt_lemma_6_2
-- name    : SampMinEnt.lemma_6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:17:48.686836+00:00
-- url     : https://prove2.me/theorems/b18b4438-b119-512d-bfd1-576746b710e9
-- title:
--   Lemma 6.2, p. 27 — $Q^{\alpha^j}Q^{\alpha^k}=Q^{\alpha^k}Q^{\alpha^j}=Q^{\alpha^j}$ for $j\ge k$, and pairwise orthogonality at fixed $j$
-- statement:
--   Setting of Section 6: $|\Psi\rangle$ a unit vector on $X^nER$ purifying $\rho_{X^nE}$, $\rho_{X^nE}$ classical on $X^n$, $\sigma_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma_E$, $m\ge1$, and the split states of Definition 6.1. For levels $k\le j$ in $[n]$ and $\alpha^j\in[m]^j$ with prefix $\alpha^k$: $Q^{\alpha^j}_{X_{\le j}R}Q^{\alpha^k}_{X_{\le k}R}=Q^{\alpha^k}_{X_{\le k}R}Q^{\alpha^j}_{X_{\le j}R}=Q^{\alpha^j}_{X_{\le j}R}$. For fixed $j$, the $Q^{\alpha^j}_{X_{\le j}R}$, $\alpha^j\in[m]^j$, are pairwise orthogonal.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: a cq state ρ_{X^nE} with purification |Ψ_{X^nER}⟩ and σ_E ≥ 0 (p. 27) → a unit vector Ψ on ((Fin n → X) × E) × R (R any finite system) with tr_R|Ψ⟩⟨Ψ| classical on X^n, σ ≥ 0, supp ρ_E ⊆ supp σ_E (footnote 14), m ≥ 1 (Section6Setting); reason: the standing assumptions of Section 6; the purifying system is any finite type
--   - encoding: levels j ≥ k in [n] and α^j = (α_j, α^{j−1}) → levels j+1 ≥ k+1 with k ≤ j < n; α^j : Fin (j+1) → Fin m with α^k its prefix; reason: 0-based indexing; newest label last
--   - reading: Q^{α^j} the Corollary 5.5 projector (Schmidt vectors of (36)) → the spectral projector excluding the kernel; reason: the proof relies on Remark 5.7, which holds only under this reading
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 6.2, p. 27 (PDF 27)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_1a.hex_59.Def_SampMinEnt_Samplers
import Definitions.hex_15.hex_25.Def_SampMinEnt_Blocks
import Definitions.hex_99.hex_49.Def_SampMinEnt_Splitting
import Definitions.hex_03.hex_06.Def_SampMinEnt_SplitStates

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma 6.2, p. 27: "For all j ≥ k and α^j ∈ [m]^j we have
Q^{α^j}_{X_{≤j}R} Q^{α^k}_{X_{≤k}R} = Q^{α^k}_{X_{≤k}R} Q^{α^j}_{X_{≤j}R} = Q^{α^j}_{X_{≤j}R}. Moreover, the
operators {Q^{α^j}_{X_{≤j}R}}_{α^j∈[m]^j} are pairwise orthogonal for a fixed j ∈ [n]."
Levels `j, k ∈ [n]` are `j + 1, k + 1` with `k ≤ j < n`; `α^k` is the length-`k` prefix of `α^j`.
-/

namespace SampMinEnt

/-- Lemma 6.2: nesting and orthogonality of the splitting projectors of Definition 6.1. -/
theorem lemma_6_2 {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] {n : ℕ} (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (hset : Section6Setting Ψ σ m) :
    (∀ (j k : ℕ) (hj : j < n) (hkj : k ≤ j) (α : Fin (j + 1) → Fin m),
      splitProj Ψ σ m j hj α * splitProj Ψ σ m k (by omega) (pre α (k + 1) (by omega)) =
          splitProj Ψ σ m j hj α ∧
        splitProj Ψ σ m k (by omega) (pre α (k + 1) (by omega)) * splitProj Ψ σ m j hj α =
          splitProj Ψ σ m j hj α) ∧
    (∀ (j : ℕ) (hj : j < n) (α β : Fin (j + 1) → Fin m), α ≠ β →
      splitProj Ψ σ m j hj α * splitProj Ψ σ m j hj β = 0) := by sorry

end SampMinEnt
