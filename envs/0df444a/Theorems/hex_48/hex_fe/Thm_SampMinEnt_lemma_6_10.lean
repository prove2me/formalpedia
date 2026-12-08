-- Prove2me | Theorems.hex_48.hex_fe.Thm_SampMinEnt_lemma_6_10
-- name    : SampMinEnt.lemma_6_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:21:02.576834+00:00
-- url     : https://prove2.me/theorems/48fe4a2f-fc40-5715-8583-a221a43b2ccd
-- title:
--   Lemma 6.10, p. 34 — $w^S_{\hat\rho}(T_n)\ge v^S_{\hat\rho}(T_n)$
-- statement:
--   Setting of Section 6: $|\Psi\rangle$ a unit vector on $X^nER$ purifying $\rho_{X^nE}$, $\rho_{X^nE}$ classical on $X^n$, $\sigma_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma_E$, $m\ge1$, and the split states of Definition 6.1. For $\lambda\in\mathbb R$, $S\subseteq[n]$, $\Gamma=\Gamma(\lambda,S)$: $\min_{\alpha^n}w^S_{\hat\rho}(T_n,\alpha^n)\ge\min_{\alpha^n}v^S_{\hat\rho}(T_n,\alpha^n)$, where $w^S_{\hat\rho}(T_n,\alpha^n)=H(\emptyset|E)_{\hat\rho^{\alpha^n}/\sigma}+\sum_{j\in S}H(X_j|X_{>j\cap S}E)_{\hat\rho^{\alpha^j}}$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: a cq state ρ_{X^nE} with purification |Ψ_{X^nER}⟩ and σ_E ≥ 0 (p. 27) → a unit vector Ψ on ((Fin n → X) × E) × R (R any finite system) with tr_R|Ψ⟩⟨Ψ| classical on X^n, σ ≥ 0, supp ρ_E ⊆ supp σ_E (footnote 14), m ≥ 1 (Section6Setting); reason: the standing assumptions of Section 6; the purifying system is any finite type
--   - generalization: λ > 0 fixed before the statement (p. 33, Definition 6.8) → every real λ; reason: the proof never uses λ > 0; λ > 0 is a special case
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 6.10, p. 34 (PDF 34)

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
König, Renner, arXiv:0712.4291v1, Lemma 6.10, p. 34: "w^S_ρ̂(T_n) ≥ v^S_ρ̂(T_n)." With
w^S_ρ̂(T_n, α^n) = H(∅|E)_{ρ̂^{α^n}/σ} + Σ_{j∈S} H(X_j|X_{>j∩S}E)_{ρ̂^{α^j}} (Figure 7) and the setting of
Lemma 6.9 (Γ = Γ(λ, S)).
-/

namespace SampMinEnt

/-- Lemma 6.10, for every real `λ` and `S ⊆ [n]`, with `Γ = Γ(λ, S)`. -/
theorem lemma_6_10 {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] {n : ℕ} (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (hset : Section6Setting Ψ σ m) (lam : ℝ) (S : Finset (Fin n)) :
    (⨅ α : Fin n → Fin m, recPathWeight Ψ σ m (goodPaths Ψ σ m lam S) S α) ≤
      ⨅ α : Fin n → Fin m, recPathWeightW Ψ σ m (goodPaths Ψ σ m lam S) S α := by sorry

end SampMinEnt
