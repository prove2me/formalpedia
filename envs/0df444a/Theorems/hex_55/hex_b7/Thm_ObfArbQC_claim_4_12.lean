-- Prove2me | Theorems.hex_55.hex_b7.Thm_ObfArbQC_claim_4_12
-- name    : ObfArbQC.claim_4_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:58.037962+00:00
-- url     : https://prove2.me/theorems/55b7e30b-40c9-5d44-93ac-b17d6c9dc1cb
-- title:
--   Claim 4.12: a unitary almost fixing a projector is $O(\delta)$-close to a unitary fixing it
-- statement:
--   There is an absolute constant $C>0$ such that the following holds on every finite-dimensional Hilbert space. Let $V$ be a unitary and $\Pi$ an orthogonal projector with
--   $$\|V\Pi-\Pi\|_{\mathsf{op}}\le\delta<\tfrac12 .$$
--   Then there is a unitary $W$ with
--
--   1. $\|V-W\|_{\mathsf{op}}\le C\,\delta$, and
--   2. $W\Pi=\Pi$.
--
--   Claim 4.11 applies this to $V=V_1^\dagger(U\otimes I_{n'})V_0$ and $\Pi=|1^{m'-n}\rangle\langle1^{m'-n}|\otimes I_n$.
--
--   Differences from the source:
--   - reading: O(δ) → C·δ for one absolute constant C > 0 chosen before the space, V, Π and δ; reason: big-O in the claim is uniform; the proof gives C = 1 + 4√2
--   - encoding: unitary operator and projector on the ambient Hilbert space → on any finite-dimensional space ℂ^ι; reason: the claim is used on ℂ^{2^{m'}}; Jordan's lemma is finite-dimensional
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Claim 4.12, pp. 37-38 (PDF 37-38)

import Mathlib
import Definitions.hex_50.hex_57.Def_ObfArbQC_Prelim_Quantum

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Claim 4.12** (arXiv:2601.08969v2, p. 37): there is an absolute constant `C` such that for every
unitary `V` and projector `Π` (on any finite-dimensional space) with `‖VΠ − Π‖_op ≤ δ < 1/2` there is a
unitary `W` with `‖V − W‖_op ≤ C δ` and `WΠ = Π`. -/
theorem claim_4_12 : ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : UGrp ι) (P : Op ι), IsProjector P →
      ∀ δ : ℝ, opNorm ((V : Op ι) * P - P) ≤ δ → δ < 1 / 2 →
        ∃ W : UGrp ι, opNorm ((V : Op ι) - (W : Op ι)) ≤ C * δ ∧ (W : Op ι) * P = P := by sorry

end ObfArbQC
