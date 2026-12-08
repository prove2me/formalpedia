-- Prove2me | Theorems.hex_ba.hex_f9.Thm_SampMinEnt_lemma_6_11
-- name    : SampMinEnt.lemma_6_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:21:54.358313+00:00
-- url     : https://prove2.me/theorems/baf9e403-ab20-5042-a395-898916d64fec
-- title:
--   Lemma 6.11 (corrected: $T_j$ in (55)), pp. 34-35 — $w^S_{\hat\rho}(T_{j-1})\ge w^S_{\hat\rho}(T_j)-2\log m$ and $w^S_{\hat\rho}(T_0)\ge w^S_{\hat\rho}(T_n)-2n\log m$
-- statement:
--   Setting of Section 6: $|\Psi\rangle$ a unit vector on $X^nER$ purifying $\rho_{X^nE}$, $\rho_{X^nE}$ classical on $X^n$, $\sigma_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma_E$, $m\ge1$, and the split states of Definition 6.1. For $\lambda\in\mathbb R$, $S\subseteq[n]$, $\Gamma=\Gamma(\lambda,S)$, let $W_j=w^S_{\hat\rho}(T_j)=\min_{\alpha^j\in[m]^j}\big[H(X_{>j\cap S}|E)_{\hat\rho^{\alpha^j}/\sigma}+\sum_{i\le j,i\in S}H(X_i|X_{>i\cap S}E)_{\hat\rho^{\alpha^i}}\big]$ for $j=0,\dots,n$ (55). Then $W_{j-1}\ge W_j-2\log m$ for every $j\in[n]$ (53), and $W_0\ge W_n-2n\log m$ (54).
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: a cq state ρ_{X^nE} with purification |Ψ_{X^nER}⟩ and σ_E ≥ 0 (p. 27) → a unit vector Ψ on ((Fin n → X) × E) × R (R any finite system) with tr_R|Ψ⟩⟨Ψ| classical on X^n, σ ≥ 0, supp ρ_E ⊆ supp σ_E (footnote 14), m ≥ 1 (Section6Setting); reason: the standing assumptions of Section 6; the purifying system is any finite type
--   - generalization: λ > 0 fixed before the statement (p. 33, Definition 6.8) → every real λ; reason: the proof never uses λ > 0; λ > 0 is a special case
--   - correction: (55): w^S_ρ̂(T_n, α^j) = H(X_{>j∩S}|E) + Σ_{i≤j, i∈S} … → the path value of T_j, w^S_ρ̂(T_j, α^j); reason: typo: the left side of (55) is the value of T_j (the sentence introducing (55) defines w^S_ρ̂(T_j) = min_{α^j} w^S_ρ̂(T_j, α^j)); no instance excluded
--   - encoding: 'there is a sequence T_{n−1}, …, T_1 of intermediate trees' with values (55) → the explicit values W_j of (55); reason: the trees enter the statement only through these values, which the proof and Lemma 6.12 use
--   - encoding: X_{>n∩S} = ∅ in W_n → H(X_∅|E) with a one-point system; reason: p. 17: equal to H(∅|E)
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 6.11, p. 34 (PDF 34)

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
König, Renner, arXiv:0712.4291v1, Lemma 6.11, pp. 34-35: "There is a sequence T_{n−1}, …, T_1 of
intermediate trees such that w^S_ρ̂(T_{j−1}) ≥ w^S_ρ̂(T_j) − 2 log m for all j ∈ [n], (53) where T_0 is
the tree in Figure 8, and T_n is the original tree (see Figure 3). In particular,
w^S_ρ̂(T_0) ≥ w^S_ρ̂(T_n) − 2n log m. (54) Here X_{>j∩S} denotes (X_i)_{i∈S, i>j} (this is equal to ∅ if
j > n). In these expressions, the value of the tree T_j is equal to w^S_ρ̂(T_j) =
min_{α^j∈[m]^j} w^S_ρ̂(T_j, α^j) where w^S_ρ̂(T_n, α^j) = H(X_{>j∩S}|E)_{ρ̂^{α^j}/σ} +
Σ_{i≤j, i∈S} H(X_i|X_{>i∩S}E)_{ρ̂^{α^i}}. (55)"
Typo in (55): its left side is the path value w^S_ρ̂(T_j, α^j) of T_j. The trees are encoded by their
values `treeW … j` (55), `j = 0, …, n`; setting of Lemma 6.9 (Γ = Γ(λ, S)).
-/

namespace SampMinEnt

/-- Lemma 6.11 (53) and (54) for the values (55) of the trees `T_j`, with `Γ = Γ(λ, S)`. -/
theorem lemma_6_11 {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] {n : ℕ} (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (hset : Section6Setting Ψ σ m) (lam : ℝ) (S : Finset (Fin n)) :
    (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n),
      treeW Ψ σ m (goodPaths Ψ σ m lam S) S j hjn - ((2 * Real.logb 2 m : ℝ) : EReal) ≤
        treeW Ψ σ m (goodPaths Ψ σ m lam S) S (j - 1) (by omega)) ∧
    (treeW Ψ σ m (goodPaths Ψ σ m lam S) S n le_rfl - ((2 * n * Real.logb 2 m : ℝ) : EReal) ≤
      treeW Ψ σ m (goodPaths Ψ σ m lam S) S 0 (Nat.zero_le n)) := by sorry

end SampMinEnt
