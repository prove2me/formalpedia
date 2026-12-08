-- Prove2me | Theorems.hex_ca.hex_45.Thm_SampMinEnt_theorem_6_13
-- name    : SampMinEnt.theorem_6_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:24:54.18379+00:00
-- url     : https://prove2.me/theorems/ca45cf40-d2a8-575d-a0c2-8a8360f642bd
-- title:
--   Theorem 6.13, p. 37 — recombining: for the leaf distribution $\omega$, the recombined $\bar\rho$ has high $H(X_S|E)_{\bar\rho/\sigma}$ at distance $\sqrt{1-\omega(\Gamma(\lambda,S))}$
-- statement:
--   Setting of Section 6: $|\Psi\rangle$ a unit vector on $X^nER$ purifying $\rho_{X^nE}$, $\rho_{X^nE}$ classical on $X^n$, $\sigma_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma_E$, $m\ge1$, and the split states of Definition 6.1. Let $|X|\ge2$. The leaf distribution $\omega(\alpha^n)=\operatorname{tr}|\Psi^{\alpha^n}\rangle\langle\Psi^{\alpha^n}|$ of Lemma 6.3 (ii) is a probability distribution on $[m]^n$, and for every $\lambda\in\mathbb R$ and every nonempty $S\subseteq[n]$ the recombined state $\bar\rho_{X^nER}=|\hat\Psi\rangle\langle\hat\Psi|$, $|\hat\Psi\rangle=\sum_{\alpha^n\in\Gamma(\lambda,S)}|\Psi^{\alpha^n}\rangle$ (48), is subnormalised and satisfies
--   $$\frac{H(X_S|E)_{\bar\rho/\sigma}}{|S|\log|X|}\ge\lambda-\frac{2n\log m}{|S|\log|X|},\qquad H(\emptyset|E)_{\bar\rho/\sigma}\ge H(\emptyset|E)_{\rho/\sigma},\qquad\tfrac12\|\bar\rho_{X^nER}-\rho_{X^nER}\|\le\sqrt{1-\omega(\Gamma(\lambda,S))},$$
--   where $\rho_{X^nER}=|\Psi\rangle\langle\Psi|$ and $\Gamma(\lambda,S)$ is the set of $\lambda$-good paths (58). The first bound is stated multiplied by $|S|\log|X|$. In particular there is a distribution $\omega$ such that for every $\lambda$ and $S$ some subnormalised $\bar\rho$ satisfies the three conclusions, as printed.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: a cq state ρ_{X^nE} with purification |Ψ_{X^nER}⟩ and σ_E ≥ 0 (p. 27) → a unit vector Ψ on ((Fin n → X) × E) × R (R any finite system) with tr_R|Ψ⟩⟨Ψ| classical on X^n, σ ≥ 0, supp ρ_E ⊆ supp σ_E (footnote 14), m ≥ 1 (Section6Setting); reason: the standing assumptions of Section 6; the purifying system is any finite type
--   - generalization: there is a distribution ω, and for each S there is a subnormalised ρ̄ → ω is the leaf distribution of Lemma 6.3 (ii) and ρ̄ = |Ψ̂⟩⟨Ψ̂| is the recombined state (48) for Γ = Γ(λ, S), the objects the proof names (p. 37); reason: stating the property for these explicit objects implies the printed existential statement
--   - generalization: λ fixed before the theorem ('we fix λ > 0', p. 33) → every real λ, with the same ω for all λ and S; reason: the leaf distribution does not depend on λ or S and the proof never uses λ > 0; Lemma 6.20 applies the theorem at Theorem 6.16's λ, which can be ≤ 0
--   - encoding: the bound divided by |S| log|X| → the bound multiplied out by |S| log|X| > 0, with S ≠ ∅ and |X| ≥ 2; reason: the quotient is only meaningful for |S| log|X| > 0; multiplying by a positive number changes no instance
--   - encoding: S ⊂ [n] any subset → S nonempty; reason: |S| log|X| is a divisor in the first bound
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Theorem 6.13, p. 37 (PDF 37)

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
König, Renner, arXiv:0712.4291v1, Theorem 6.13 ("Recombining"), p. 37: "There is a probability
distribution ω on [m]^n such that for any subset S ⊂ [n], there is a subnormalised state ρ̄_{X^nER}
with H(X_S|E)_{ρ̄/σ}/(|S| log|X|) ≥ λ − 2n log m/(|S| log|X|), H(∅|E)_{ρ̄/σ} ≥ H(∅|E)_{ρ/σ} at distance
½‖ρ̄_{X^nER} − ρ_{X^nER}‖ ≤ √(1 − ω(Γ(λ, S))), from the original state ρ_{X^nER}, where
Γ(λ, S) ⊂ [m]^n is the set of paths α^n ∈ [m]^n such that H(∅|E)_{ρ^{α^n}/σ} +
Σ_{j∈S} H(X_j|X_{>j}E)_{ρ^{α^j}} ≥ λ|S| log|X| for all α = α^n ∈ Γ(λ, S). (58)"
Proof, p. 37: "Let ω be the probability distribution introduced in Lemma 6.3. We set ρ̄ = ρ̂^{α^0} equal
to the partially recombined state (48)."
λ is fixed before the theorem (p. 33, "we fix λ > 0"); here λ is any real. The statement names the
objects of the proof: ω is the leaf distribution `leafDist` of Lemma 6.3 (ii), which does not depend
on λ or S, and ρ̄ = |Ψ̂⟩⟨Ψ̂| is the recombined state of Definition 6.5 for Γ = Γ(λ, S); this implies the
printed existential statement. The first bound is multiplied by `|S| log|X| > 0` (`S ≠ ∅`, `|X| ≥ 2`).
-/

namespace SampMinEnt

/-- Theorem 6.13, with the distribution `ω` and the state `ρ̄` of its proof: the leaf distribution
`ω(α^n) = tr|Ψ^{α^n}⟩⟨Ψ^{α^n}|` is a probability distribution on `[m]^n`, and for every real `λ` and
every nonempty `S ⊆ [n]` the recombined state `ρ̄ = |Ψ̂⟩⟨Ψ̂|`, `|Ψ̂⟩ = Σ_{α^n ∈ Γ(λ,S)} |Ψ^{α^n}⟩`, is
subnormalised and satisfies the three conclusions. -/
theorem theorem_6_13 {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] {n : ℕ} (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (hset : Section6Setting Ψ σ m) (hX : 2 ≤ Fintype.card X) :
    IsProbDist (leafDist Ψ σ m) ∧
      ∀ (lam : ℝ) (S : Finset (Fin n)), S.Nonempty →
        let ρbar : Matrix (((Fin n → X) × E) × R) (((Fin n → X) × E) × R) ℂ :=
          proj (recState Ψ σ m (goodPaths Ψ σ m lam S) 0 (Nat.zero_le n) Fin.elim0)
        IsSubnormalized ρbar ∧
          (((lam * S.card * Real.logb 2 (Fintype.card X) - 2 * n * Real.logb 2 m) : ℝ) : EReal) ≤
            entXE S (ptraceRight ρbar) σ ∧
          entEmptyE (stateXE Ψ) σ ≤ entEmptyE (ptraceRight ρbar) σ ∧
          traceNorm (ρbar - proj Ψ) / 2 ≤
            Real.sqrt (1 - ∑ α ∈ goodPaths Ψ σ m lam S, leafDist Ψ σ m α) := by sorry

end SampMinEnt
