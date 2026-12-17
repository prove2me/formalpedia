-- Prove2me | Theorems.hex_aa.hex_df.Thm_ObfArbQC_lemma_3_8
-- name    : ObfArbQC.lemma_3_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:13.363318+00:00
-- url     : https://prove2.me/theorems/aadf9d0c-1744-5de9-987e-08803c8f098a
-- title:
--   Lemma 3.8: $\|O^{T_2}\|_{\mathsf{op}}\le d\,\|O\|_{\mathsf{op}}$
-- statement:
--   Let $d\ge 0$ and let $O$ be any operator on $\mathbb C^d\otimes\mathbb C^d$, with partial transpose on the second factor $O^{T_2}$ (Definition 2.8: $|x\rangle\langle y|\otimes|z\rangle\langle w|\mapsto|x\rangle\langle y|\otimes|w\rangle\langle z|$). Then
--   $$\big\|O^{T_2}\big\|_{\mathsf{op}}\le d\cdot\|O\|_{\mathsf{op}}.$$
--
--   The lemma converts the operator-norm closeness of a twirl to its Haar value into closeness of its partial transpose, which is how condition (1) of [MH25] is derived from the restricted-design condition in the proof of Theorem 3.7.
--
--   Differences from the source: none.
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Lemma 3.8, p. 15 (PDF 15)

import Mathlib
import Definitions.hex_50.hex_57.Def_ObfArbQC_Prelim_Quantum

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Lemma 3.8** (arXiv:2601.08969v2, p. 15): for every operator `O` on `(ℂ^d)^{⊗2}`,
`‖O^{T₂}‖_op ≤ d · ‖O‖_op`. -/
theorem lemma_3_8 (d : ℕ) (O : Op (Fin d × Fin d)) :
    opNorm (partialTranspose2 O) ≤ (d : ℝ) * opNorm O := by sorry

end ObfArbQC
