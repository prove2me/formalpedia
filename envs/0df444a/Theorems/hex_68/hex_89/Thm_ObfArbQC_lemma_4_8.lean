-- Prove2me | Theorems.hex_68.hex_89.Thm_ObfArbQC_lemma_4_8
-- name    : ObfArbQC.lemma_4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:38.36588+00:00
-- url     : https://prove2.me/theorems/6889df1b-dde0-5ffd-840d-0fd33c85d1d0
-- title:
--   Lemma 4.8: $\mathcal U(2^m)|_\Phi$ is non-empty and closed under the two multiplications
-- statement:
--   Let $\Phi:\mathcal D_n\to\mathcal D_{n'}$ be a quantum map and $m\ge n+2n'$. Then the set $\mathcal U(2^m)|_\Phi$ of $m$-qubit unitary extensions of $\Phi$ (Definition 4.7) is non-empty, and it is closed under
--
--   1. left multiplication by $U\otimes I_{n'}$ for every $(m-n')$-qubit unitary $U\in\mathcal U(2^{m-n'})$, and
--   2. right multiplication by every $m$-qubit unitary $U'\in\mathcal U(\mathrm{span}\{|x\rangle\}_{x\in[2^m-2^n]})$, i.e. every unitary fixing each $|1^{m-n},y\rangle$.
--
--   These closure properties are what makes the invariant measure $\mu^{\mathsf{unif}}_\Phi$ of Lemma 4.9 well defined.
--
--   **Formalization Note** The width is written $m=r+n'$, so $m\ge n+2n'$ reads $n+n'\le r$.
--
--   Differences from the source:
--   - encoding: width m with m ≥ n + 2n' → width r + n' with n + n' ≤ r; reason: the same set of widths; the form types U ⊗ I_{n'}
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Lemma 4.8 and Definition 4.7, p. 29 (PDF 29)

import Mathlib
import Definitions.hex_ee.hex_1a.Def_ObfArbQC_Ext_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Lemma 4.8** (arXiv:2601.08969v2, p. 29): for a quantum map `Φ : D_n → D_{n'}` and
`m = r + n' ≥ n + 2n'`, the set `U(2^m)|_Φ` is non-empty and closed under left multiplication by
`U ⊗ I_{n'}` for any `U ∈ U(2^{m−n'})` and under right multiplication by any
`U' ∈ U(span{|x⟩}_{x ∈ [2^m − 2^n]})`. -/
theorem lemma_4_8 (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n'))
    (hΦ : IsCPTP Φ) :
    (extSet r n n' Φ).Nonempty ∧
    (∀ V ∈ extSet r n n' Φ, ∀ U : UGrp (Bits r), kronIdU n' U * V ∈ extSet r n n' Φ) ∧
    (∀ V ∈ extSet r n n' Φ, ∀ U' : UGrp (Bits (r + n')),
      IsCoordUnitary (ancT (r + n') n) U' → V * U' ∈ extSet r n n' Φ) := by sorry

end ObfArbQC
