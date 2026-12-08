-- Prove2me | Theorems.hex_79.hex_d7.Thm_SampMinEnt_lemma_6_12
-- name    : SampMinEnt.lemma_6_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:21:54.899028+00:00
-- url     : https://prove2.me/theorems/79d7c320-d8da-5015-9103-13dd9d469cf6
-- title:
--   Lemma 6.12, p. 36 — $H(X_S|E)_{\hat\rho^{\alpha^0}/\sigma}\ge\lambda|S|\log|X|-2n\log m$
-- statement:
--   Setting of Section 6: $|\Psi\rangle$ a unit vector on $X^nER$ purifying $\rho_{X^nE}$, $\rho_{X^nE}$ classical on $X^n$, $\sigma_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma_E$, $m\ge1$, and the split states of Definition 6.1. Let $|X|\ge2$, $\lambda\in\mathbb R$, $S\subseteq[n]$ nonempty and $\Gamma=\Gamma(\lambda,S)$. Then $\frac{H(X_S|E)_{\hat\rho^{\alpha^0}/\sigma}}{|S|\log|X|}\ge\lambda-\frac{2n\log m}{|S|\log|X|}$, stated as $H(X_S|E)_{\hat\rho^{\alpha^0}/\sigma}\ge\lambda|S|\log|X|-2n\log m$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: a cq state ρ_{X^nE} with purification |Ψ_{X^nER}⟩ and σ_E ≥ 0 (p. 27) → a unit vector Ψ on ((Fin n → X) × E) × R (R any finite system) with tr_R|Ψ⟩⟨Ψ| classical on X^n, σ ≥ 0, supp ρ_E ⊆ supp σ_E (footnote 14), m ≥ 1 (Section6Setting); reason: the standing assumptions of Section 6; the purifying system is any finite type
--   - generalization: λ > 0 fixed before the statement (p. 33, Definition 6.8) → every real λ; reason: the proof never uses λ > 0; λ > 0 is a special case
--   - encoding: the bound divided by |S| log|X| → the bound multiplied out by |S| log|X| > 0, with S ≠ ∅ and |X| ≥ 2; reason: the quotient is only meaningful for |S| log|X| > 0; multiplying by a positive number changes no instance
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 6.12, p. 36 (PDF 36)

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
König, Renner, arXiv:0712.4291v1, Lemma 6.12, p. 36: "Let S ⊂ [n] be arbitrary and let
Γ(λ, S) ⊂ [m]^n be the set of λ-good paths for S as in Definition 6.8. Let {ρ̂^{α^j}} be the
corresponding partially recombined states as in Definition 6.5. Then
H(X_S|E)_{ρ̂^{α^0}/σ}/(|S| log|X|) ≥ λ − 2n log m/(|S| log|X|)."
The quotient by `|S| log|X|` is meaningful for `S ≠ ∅`, `|X| ≥ 2`; the statement is multiplied out.
-/

namespace SampMinEnt

/-- Lemma 6.12 (multiplied by `|S| log|X| > 0`), for every real `λ` and nonempty `S`. -/
theorem lemma_6_12 {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] {n : ℕ} (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (hset : Section6Setting Ψ σ m) (hX : 2 ≤ Fintype.card X) (lam : ℝ) (S : Finset (Fin n))
    (hS : S.Nonempty) :
    (((lam * S.card * Real.logb 2 (Fintype.card X) - 2 * n * Real.logb 2 m) : ℝ) : EReal) ≤
      entXE S (stateXE (recState Ψ σ m (goodPaths Ψ σ m lam S) 0 (Nat.zero_le n) Fin.elim0)) σ := by sorry

end SampMinEnt
