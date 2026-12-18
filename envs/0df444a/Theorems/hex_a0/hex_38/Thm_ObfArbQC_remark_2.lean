-- Prove2me | Theorems.hex_a0.hex_38.Thm_ObfArbQC_remark_2
-- name    : ObfArbQC.remark_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:25.638137+00:00
-- url     : https://prove2.me/theorems/a0380045-6a0f-5799-ad8b-149e48213636
-- title:
--   Remark 2: $\mu^{\mathsf{unif}}_\Phi$ is the law of $(U\otimes I_{n'})VU'$ for any extension $V$
-- statement:
--   Let $\Phi:\mathcal D_n\to\mathcal D_{n'}$, $m\ge n+2n'$ and let $V\in\mathcal U(2^m)|_\Phi$ be any unitary extension of $\Phi$. If $U\sim\mu^{\mathsf{Haar}}_{2^{m-n'}}$ and $U'\sim\mu^{\mathsf{Haar}}_{\mathrm{span}\{|x\rangle\}_{x\in[2^m-2^n]}}$ are independent, then
--   $$(U\otimes I_{n'})\,V\,U'\ \sim\ \mu^{\mathsf{unif}}_\Phi(2^m).$$
--
--   In the proof of Theorem 4.10 this identifies the distribution of $(R'\otimes I_{n'})(\mathrm{ctrl}_{1^\lambda}\text{-}U_Q)R$ with $\mu^{\mathsf{unif}}_{\Phi^*}$, and couples the ideal functionalities of two close maps.
--
--   Differences from the source:
--   - encoding: width m with m ≥ n + 2n' → width r + n' with n + n' ≤ r; reason: the same set of widths
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Remark 2, p. 32 (PDF 32)

import Mathlib
import Definitions.hex_ee.hex_1a.Def_ObfArbQC_Ext_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Remark 2** (arXiv:2601.08969v2, p. 32): `μ^unif_Φ(2^m)` is the law of `(U ⊗ I_{n'}) V U'` for
`U ∼ μ^Haar_{2^{m−n'}}`, `U' ∼ μ^Haar_{span{|x⟩}_{x∈[2^m−2^n]}}` (independent) and **any**
`V ∈ U(2^m)|_Φ`. -/
theorem remark_2 (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n'))
    (V : UGrp (Bits (r + n'))) (hV : V ∈ extSet r n n' Φ) :
    ((haarU (Bits r)).prod (haarOn (ancT (r + n') n))).map (fV V) = muUnif r n n' Φ := by sorry

end ObfArbQC
