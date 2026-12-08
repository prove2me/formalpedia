-- Prove2me | Theorems.hex_57.hex_cc.Thm_SampMinEnt_lemma_6_7
-- name    : SampMinEnt.lemma_6_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:20:23.644051+00:00
-- url     : https://prove2.me/theorems/57ccf54a-d8b6-5ccd-885d-aa5e1a16e9e6
-- title:
--   Lemma 6.7, p. 32 — $\min_{\alpha_i}H(X_A|E)_{\hat\rho^{\alpha^i}/\sigma}-2\log m\le H(X_A|E)_{\hat\rho^{\alpha^{i-1}}/\sigma}$
-- statement:
--   Setting of Section 6: $|\Psi\rangle$ a unit vector on $X^nER$ purifying $\rho_{X^nE}$, $\rho_{X^nE}$ classical on $X^n$, $\sigma_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma_E$, $m\ge1$, and the split states of Definition 6.1. For any $\Gamma\subseteq[m]^n$, any $A\subseteq[n]$ (possibly empty), $i\in[n]$ and $\alpha^{i-1}\in[m]^{i-1}$: $\min_{\alpha_i\in[m]}H(X_A|E)_{\hat\rho^{\alpha^i}/\sigma}-2\log m\le H(X_A|E)_{\hat\rho^{\alpha^{i-1}}/\sigma}$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: a cq state ρ_{X^nE} with purification |Ψ_{X^nER}⟩ and σ_E ≥ 0 (p. 27) → a unit vector Ψ on ((Fin n → X) × E) × R (R any finite system) with tr_R|Ψ⟩⟨Ψ| classical on X^n, σ ≥ 0, supp ρ_E ⊆ supp σ_E (footnote 14), m ≥ 1 (Section6Setting); reason: the standing assumptions of Section 6; the purifying system is any finite type
--   - encoding: A = ∅ allowed, meaning H(∅|E) → H(X_∅|E) with the one-point system X_∅; reason: p. 17: H(∅|B) equals H(A|B) for a trivial A
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 6.7, p. 32 (PDF 32)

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
König, Renner, arXiv:0712.4291v1, Lemma 6.7, p. 32: "For all A ⊆ [n] (possibly empty), i ∈ [n] and
α^{i−1} ∈ [m]^{i−1}, min_{α_i∈[m]} H(X_A|E)_{ρ̂^{α^i}/σ} − 2 log m ≤ H(X_A|E)_{ρ̂^{α^{i−1}}/σ}."
Level `i ∈ [n]` is `i' + 1` with `i' < n`; `α^i = (α^{i−1}, α_i)` is `Fin.snoc`. `Γ` is arbitrary
(Definition 6.5).
-/

namespace SampMinEnt

/-- Lemma 6.7, for an arbitrary `Γ ⊆ [m]^n` and any (possibly empty) `A ⊆ [n]`. -/
theorem lemma_6_7 {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] {n : ℕ} (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (hset : Section6Setting Ψ σ m) (Γ : Finset (Fin n → Fin m)) (A : Finset (Fin n)) (i : ℕ) (hi : i < n)
    (α : Fin i → Fin m) :
    (⨅ a : Fin m, entXE A (stateXE (recState Ψ σ m Γ (i + 1) hi (Fin.snoc α a))) σ) -
        ((2 * Real.logb 2 m : ℝ) : EReal) ≤
      entXE A (stateXE (recState Ψ σ m Γ i hi.le α)) σ := by sorry

end SampMinEnt
