-- Prove2me | Theorems.hex_80.hex_4f.Thm_ObfArbQC_algorithm_1_faithful
-- name    : ObfArbQC.algorithm_1_faithful
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:15.749053+00:00
-- url     : https://prove2.me/theorems/804f8383-2865-5791-97ad-cdc8a8ee66ff
-- title:
--   Algorithm 1: $\mathsf{Ideal}_{\lambda,p,\Phi}$ of Figure 1 is efficiently implementable from any circuit computing $\Phi$
-- statement:
--   There is a QPT algorithm (Algorithm 1) which, given $1^\lambda$ and any circuit family $Q\in\mathcal Q_{\mathsf{arbitrary}}$ with parameter $p=(n,n',m,s)$ computing a family of quantum maps $\Phi$ up to negligible diamond error, implements the ideal functionality $\mathsf{Ideal}_{\lambda,p,\Phi}$ of Figure 1 with negligible statistical error: for every distinguisher making $t(\lambda)\le\mathsf{poly}(\lambda)$ forward ($b=+1$) and inverse ($b=-1$) queries on $\lambda+m$ qubits, in any order, against the implementation generated from $(1^\lambda,Q,1^{t(\lambda)})$ (memory for $t(\lambda)$ queries),
--   $$\Big|\Pr\big[1\leftarrow\mathcal D^{\mathsf{Alg}_1(1^\lambda,Q)}\big]-\Pr_{W\leftarrow\mu^{\mathsf{unif}}_\Phi(2^{\lambda+m})}\big[1\leftarrow\mathcal D^{W,W^\dagger}\big]\Big|=\mathsf{negl}(\lambda).$$
--   This is the faithfulness requirement of Definition 4.5 for Figure 1's functionality; it holds unconditionally.
--
--   Differences from the source:
--   - reading: implements Ideal_{λ,p,Φ} with at most negl(λ) statistical error in diamond distance → every distinguisher making polynomially many forward and inverse queries has negligible advantage; reason: the functionality is interactive and stateful; the proof (hybrids Alg_0-Alg_3, p. 37) establishes exactly this
--   - reading: a QPT algorithm given 1^λ and Q → a stateful machine (memory size, initialization, forward and inverse responses) generated in polynomial time from (1^λ, code of Q, 1^T), run with query budget T = t(λ), the distinguisher's number of queries; reason: uniform QPT with classical input; Algorithm 1's relation registers L, R, L', R' grow by one pair per answered query, so the memory must be allowed to depend on the number of queries (a machine whose memory is fixed before the number of queries cannot record more pairs than it holds, and no bounded-memory machine is statistically indistinguishable from W, W† against unboundedly many queries)
--   - encoding: Q_arbitrary → poly-width, poly-size families of Clifford+T circuits with the convention m ≥ n + 2n' of Definition 4.1; reason: the paper assumes the convention without loss of generality
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Algorithm 1 and Section 4.3, pp. 36-37 (PDF 36-37)

import Mathlib
import Definitions.hex_22.hex_e0.Def_ObfArbQC_Obf_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Algorithm 1, Section 4.3** (arXiv:2601.08969v2, pp. 36-37): the ideal functionality
`Ideal_{λ,p,Φ}` of Figure 1 is efficiently implementable with negligible error from `1^λ` and any
circuit in `Q_arbitrary` with parameter `p` that computes `Φ` with negligible error (faithfulness of
Definition 4.5). -/
theorem algorithm_1_faithful : Faithful fig1 IsQArb cptpT := by sorry

end ObfArbQC
