-- Prove2me | Theorems.hex_73.hex_76.Thm_ObfArbQC_theorem_4_10
-- name    : ObfArbQC.theorem_4_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:30.292813+00:00
-- url     : https://prove2.me/theorems/73762489-b357-5b41-a16d-2affdd8801ad
-- title:
--   Theorem 4.10: ideal obfuscation of arbitrary quantum circuits in the classical oracle model from post-quantum one-way functions
-- statement:
--   Assume post-quantum one-way functions exist. Then there is a quantum obfuscation scheme $(\mathsf{QObf},\mathsf{QEval})$ for the class $\mathcal Q_{\mathsf{arbitrary}}$ of all polynomial-width, polynomial-size quantum circuit families in the classical oracle model such that:
--
--   1. $\mathsf{QObf}$ and $\mathsf{QEval}$ are QPT, and the scheme is functionality-preserving and functionality-preserving with reusability (Definition 4.3);
--   2. (simulation security) there is one stateful QPT simulator $\mathsf{Sim}$ such that for every QPT adversary $\mathcal A$, every $Q\in\mathcal Q_{\mathsf{arbitrary}}$ with parameter $p$, and every family of quantum maps $\Phi$ with $\|Q_\lambda(\cdot)-\Phi_\lambda(\cdot)\|_\diamond\le\mathsf{negl}(\lambda)$,
--   $$\Big|\Pr_{(\tilde\psi,F)\leftarrow\mathsf{QObf}(1^\lambda,Q)}\big[1\leftarrow\mathcal A^F(\tilde\psi)\big]-\Pr_{(\tilde\psi,F_{\mathsf{Sim}})\leftarrow\mathsf{Sim}^{\mathsf{Ideal}_{\lambda,p,\Phi}}}\big[1\leftarrow\mathcal A^{F^{\mathsf{Ideal}_{\lambda,p,\Phi}}_{\mathsf{Sim}}}(\tilde\psi)\big]\Big|=\mathsf{negl}(\lambda),$$
--   where $\mathsf{Ideal}_{\lambda,p,\Phi}$ is the functionality of Figure 1 (forward and inverse queries to $W\leftarrow\mu^{\mathsf{unif}}_\Phi(2^{\lambda+m})$);
--   3. (faithfulness) $\mathsf{Ideal}_{\lambda,p,\Phi}$ is implementable in QPT, with negligible statistical error, from $1^\lambda$ and any circuit with parameter $p$ computing $\Phi$ up to negligible error (in time polynomial in $\lambda$, the circuit size and the number of queries answered).
--
--   This is the paper's main result: the first obfuscation of general quantum circuits, including measurements and non-unitary maps, with simulation-based security.
--
--   Differences from the source:
--   - reading: satisfying Theorem 4.5 → satisfying Definition 4.5; reason: the paper prints cross-references with the wrong environment name
--   - reading: QPT adversary → non-uniform family of polynomial-size Clifford+T circuits; the assumption is against the same class; reason: the paper does not fix uniformity; non-uniform adversaries with non-uniform security assumptions is the standard pairing and the one under which non-uniform circuit families Q can be handled
--   - reading: QPT algorithms (QObf, QEval) and stateful QPT simulator → uniform: Clifford+T circuits generated in polynomial time from the classical inputs; QEval and the simulator are generated from the public (1^λ, 1^p); reason: QEval needs the parameters to evaluate; (1^λ, 1^p) is also what Ideal outputs at initialization
--   - reading: classical oracle F output by QObf → a classical description δ measured from QObf's output, evaluated by the scheme's polynomial-time algorithm, queried as |x,y⟩ ↦ |x, y ⊕ F(x)⟩; reason: an efficient classical function accessible by quantum queries
--   - reading: faithfulness: QPT algorithm implementing Ideal with negligible statistical error → every distinguisher making t(λ) ≤ poly(λ) forward and inverse queries has negligible advantage against the implementation generated with query budget 1^{t(λ)} (memory allocated for t(λ) queries, generated in time poly(λ, |Q|, t(λ))); reason: the functionality is interactive and stateful; Algorithm 1 stores one recorded pair per answered query, so its memory grows with the interaction, which a fixed-size memory models by a query budget
--   - encoding: Q_arbitrary → poly-width, poly-size families of Clifford+T circuits with the convention m ≥ n + 2n' of Definition 4.1; reason: the paper assumes the convention without loss of generality
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Theorem 4.10, Construction 2, Definitions 4.3, 4.5, Figure 1, pp. 26-27, 32-38 (PDF 26-27, 32-38)

import Mathlib
import Definitions.hex_22.hex_e0.Def_ObfArbQC_Obf_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Theorem 4.10** (arXiv:2601.08969v2, p. 32), obfuscation of arbitrary quantum circuits: assuming
post-quantum one-way functions, there is an ideal obfuscation scheme for `Q_arbitrary` in the classical
oracle model (Definitions 4.3 and 4.5) under the ideal functionality `{Ideal_{λ,p,Φ}}` of Figure 1. -/
theorem theorem_4_10 (hOWF : PQOWFExist) :
    ∃ S : Scheme, IsQObfScheme S IsQArb ∧ IsIdealObf S fig1 IsQArb cptpT := by sorry

end ObfArbQC
