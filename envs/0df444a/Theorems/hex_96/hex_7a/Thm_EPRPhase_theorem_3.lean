-- Prove2me | Theorems.hex_96.hex_7a.Thm_EPRPhase_theorem_3
-- name    : EPRPhase.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:53.767266+00:00
-- url     : https://prove2.me/theorems/967acf33-234d-512d-9572-ce1c124aa5d7
-- title:
--   Theorem 3 — the $\{K\}^+$-Hamiltonian problem is StoqMA-hard and StoqMA-complete for $\alpha\ge\beta>0>\gamma$
-- statement:
--   Theorem 3. For all real (polynomial-time computable) $\alpha,\beta,\gamma$ with $\alpha\ge\beta>0>\gamma$, let $K=\alpha|\psi^+\rangle\langle\psi^+|+\beta|\phi^+\rangle\langle\phi^+|+\gamma|\phi^-\rangle\langle\phi^-|$ (Eq. (1)). The $\{K\}^+$-Hamiltonian problem (Definition 1: $H=\sum_\ell w_\ell K_\ell$ on pairs of qubits with $0<w_\ell\le\mathrm{poly}(n)$, promise gap $\ge1/\mathrm{poly}(n)$) is StoqMA-hard, and (by Theorem 2 of [PM15]) StoqMA-complete: at some polynomial exponent every StoqMA problem reduces to it in polynomial time, and it is in StoqMA at every exponent.
--
--   Differences from the source:
--   - reading: "StoqMA-hard" / "X-complete" / "in BPP" for a problem whose weights are ≤ poly(n) and promise gap ≥ 1/poly(n) → X-hard at some polynomial exponent c of KPlus S c and in X at every exponent c (in promise-BPP at every c); reason: the paper never fixes the polynomial; convention of the published SingleInteraction.sihProblem
--   - reading: fixed real coefficients (input format unspecified) → coefficients assumed polynomial-time computable (RealPolyTime); excluded cases: non-computable reals; reason: the reductions and verifiers compute with them (p. 11 "Since K does not depend on n"); every rational or algebraic coefficient is covered
--   - encoding: H = Σ w_ℓ H_ℓ with 0 < w_ℓ ≤ poly(n), thresholds with b − a ≥ 1/poly(n) → instances (n, list of (term, ordered tuple of distinct qubits, rational weight), rational thresholds), weights in (0,(n+1)^c], codes of ≤ (n+1)^c bits, pairwise distinct (term, tuple) pairs, b − a ≥ (n+1)^{−c}, ground energy = least eigenvalue; reason: input encoding of the Local Hamiltonian problem; repeated terms on one tuple merge into one weight
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Theorem 3, p. 4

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

/-- Theorem 3 (arXiv:2604.13026v1, Theorem 3, p. 4). The `{K}⁺`-Hamiltonian problem, where `K` is
defined in Eq. (1) and `α ≥ β > 0 > γ`, is StoqMA-hard, and thus by Theorem 2 is StoqMA-complete.

**Formalization Note** `K = K(α, β, γ) = α|ψ+⟩⟨ψ+| + β|ϕ+⟩⟨ϕ+| + γ|ϕ−⟩⟨ϕ−|` (`bellTerm`, Eq. (1); the
singlet `|ψ−⟩` has energy `0`). The two conclusions are "StoqMA-hard" (at some polynomial exponent `c`
of the weight bound and promise gap, every StoqMA promise problem reduces to `KPlus {K} c` by a
polynomial-time many-one reduction) and the membership half of "StoqMA-complete" (in StoqMA at every
exponent `c`).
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
theorem theorem_3 (α β γ : ℝ) (hαβ : β ≤ α) (hβ : 0 < β) (hγ : γ < 0)
    (hα' : RealPolyTime α) (hβ' : RealPolyTime β) (hγ' : RealPolyTime γ) :
    (∃ c : ℕ, StoqMAHard sPlusCodec.encode (KPlus [twoLocal (bellTerm α β γ)] c)) ∧
      ∀ c : ℕ, InStoqMA (SingleInteraction.onCodes sPlusCodec (KPlus [twoLocal (bellTerm α β γ)] c)) := by sorry

end EPRPhase
