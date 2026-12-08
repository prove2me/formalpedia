-- Prove2me | Theorems.hex_6b.hex_54.Thm_EPRPhase_theorem_4
-- name    : EPRPhase.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:53.183351+00:00
-- url     : https://prove2.me/theorems/6b54b06f-5ea5-5b2f-8e54-5f3bf99c75d6
-- title:
--   Theorem 4 — for $0\ge\beta\ge\gamma$ the $\{K\}^+$ problem reduces to EPR*
-- statement:
--   Theorem 4. For all real (polynomial-time computable) $\alpha\ge\beta\ge\gamma$ with $0\ge\beta$, writing $K=\alpha|\psi^+\rangle\langle\psi^+|+\beta|\phi^+\rangle\langle\phi^+|+\gamma|\phi^-\rangle\langle\phi^-|$ (Eq. (1)), the $\{K\}^+$-Hamiltonian problem is reducible to the EPR* problem: there is a (polynomial-time computable) $b\in[-1,1]$ such that the $\{K\}^+$ problem is polynomial-time reducible to the $\{K^b_{\mathrm{EPR}}\}^+$ problem, $K^b_{\mathrm{EPR}}=(b+1)|\psi^+\rangle\langle\psi^+|+(b-1)|\phi^-\rangle\langle\phi^-|$.
--
--   Differences from the source:
--   - reading: fixed real coefficients (input format unspecified) → coefficients assumed polynomial-time computable (RealPolyTime); excluded cases: non-computable reals; reason: the reductions and verifiers compute with them (p. 11 "Since K does not depend on n"); every rational or algebraic coefficient is covered
--   - encoding: H = Σ w_ℓ H_ℓ with 0 < w_ℓ ≤ poly(n), thresholds with b − a ≥ 1/poly(n) → instances (n, list of (term, ordered tuple of distinct qubits, rational weight), rational thresholds), weights in (0,(n+1)^c], codes of ≤ (n+1)^c bits, pairwise distinct (term, tuple) pairs, b − a ≥ (n+1)^{−c}, ground energy = least eigenvalue; reason: input encoding of the Local Hamiltonian problem; repeated terms on one tuple merge into one weight
--   - reading: "reducible" between problems with polynomial bounds → for every exponent c some exponent c′ and a polynomial-time many-one reduction from the problem at c to the problem at c′; reason: the paper never fixes the polynomials
--   - reading: "reducible to the EPR* problem" → reducible to the {K^b_EPR}⁺ problem for one b ∈ [−1, 1] depending on K, with b polynomial-time computable; reason: EPR* is the family over b (p. 5); the proof (pp. 17–18) picks b = √b′, a root of −f(b) = b′, or b = 1
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Theorem 4, p. 5

import Mathlib
import Definitions.hex_e6.hex_43.Def_ContinuumCoulombHardness
import Definitions.hex_0e.hex_f9.Def_SingleInteraction_Supplement_StoqMA
import Definitions.hex_60.hex_41.Def_SingleInteraction_Supplement_Classes
import Definitions.hex_60.hex_50.Def_SingleInteraction_onCodes
import Definitions.hex_0f.hex_b0.Def_EPRPhase_Pauli
import Definitions.hex_27.hex_e7.Def_EPRPhase_SPlus
import Definitions.hex_75.hex_38.Def_EPRPhase_Complexity

open OAI.ContinuumCoulomb SingleInteraction.Supplement

namespace EPRPhase

/-- Theorem 4 (arXiv:2604.13026v1, Theorem 4, p. 5). The `{K}⁺`-Hamiltonian problem, where `K` is
defined in Eq. (1) and `0 ≥ β ≥ γ`, is reducible to the EPR* problem.

**Formalization Note** `K = K(α, β, γ) = α|ψ+⟩⟨ψ+| + β|ϕ+⟩⟨ϕ+| + γ|ϕ−⟩⟨ϕ−|` (`bellTerm`, Eq. (1),
with its ordering `α ≥ β ≥ γ`). The EPR* problem is the family of `{K^b_EPR}⁺`-Hamiltonian problems,
`K^b_EPR = (b+1)|ψ+⟩⟨ψ+| + (b−1)|ϕ−⟩⟨ϕ−|`, `−1 ≤ b ≤ 1` (Eq. (2), `eprStarTerm b`); "reducible to
EPR*" is read as reducible to `{K^b_EPR}⁺` for one `b ∈ [−1, 1]` depending on `K` (the proof, pp.
17–18, chooses `b`), and the `b` is polynomial-time computable.
* The `S⁺`-Hamiltonian problem (Definition 1, p. 4, with the promise of §1.1, p. 2) is
  `KPlus S c`: `H = Σ_ℓ w_ℓ H_ℓ` with `H_ℓ ∈ S` on ordered tuples of distinct qubits, rational weights
  `0 < w_ℓ ≤ (n+1)^c`, rational thresholds `a < b` with `b − a ≥ (n+1)^{−c}`; YES iff
  `λ_min(H) ≤ a`, NO iff `λ_min(H) ≥ b`. The polynomials of the paper are the exponent `c`.
* "X-complete" (`StoqMAComplete`, `NPComplete`, `QMAComplete`): X-hard (every problem of X reduces in
  polynomial time) at some exponent `c` and in X at every `c`; "in BPP" (`InBPP`): in promise-BPP at
  every `c`; "reducible" (`ReducesTo S T`): for every `c` some `c'` and a polynomial-time many-one
  reduction from `KPlus S c` to `KPlus T c'`. StoqMA, NP, QMA are the published BBT06 / NP / KSV
  classes on bit strings.
* The real coefficients of the fixed terms are assumed polynomial-time computable (`RealPolyTime`);
  the paper never says how they are given. -/
theorem theorem_4 (α β γ : ℝ) (hαβ : β ≤ α) (hβγ : γ ≤ β) (hβ : β ≤ 0)
    (hα' : RealPolyTime α) (hβ' : RealPolyTime β) (hγ' : RealPolyTime γ) :
    ∃ b : ℝ, -1 ≤ b ∧ b ≤ 1 ∧ RealPolyTime b ∧
      ReducesTo [twoLocal (bellTerm α β γ)] [twoLocal (eprStarTerm b)] := by sorry

end EPRPhase
