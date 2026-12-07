-- Prove2me | Theorems.hex_5a.hex_99.Thm_ForcedGapPS_Methods_modified_instance_equiv
-- name    : ForcedGapPS.Methods.modified_instance_equiv
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:38.312247+00:00
-- url     : https://prove2.me/theorems/5a99f3cf-a7f3-57f3-b3ad-6d9ac9ba3aad
-- title:
--   Methods, Motivating scenario (PDF 3) — the modified instance enforces $H\cdot e=\sigma$ and the prescribed $i$-th logical bit (corrected: $L^{(i)}_j$ read as $L^{(i)}_i$)
-- statement:
--   Let $(H,A,p)$ be a decoding problem with $H\in\mathbb F_2^{M\times N}$, $A\in\mathbb F_2^{K\times N}$, let $i\in\{1,\dots,K\}$, $\sigma\in\mathbb F_2^M$ and $b\in\mathbb F_2$. Let $H^{(i)}$ be $H$ with row $i$ of $A$ appended at the bottom. For every $e\in\mathbb F_2^N$,
--   $$H^{(i)}\cdot e=(\sigma,b)\iff H\cdot e=\sigma\ \text{ and }\ (A\cdot e)_i=b.$$
--   In the motivating scenario $b=1-\lambda^*_i$, so a correction of the modified instance is exactly a correction of the original instance whose $i$-th logical bit is flipped relative to the most-likely class; the forced runs use $b=1\oplus L^{(0)}_i$.
--
--   Differences from the source:
--   - correction: "enforces exactly H·e^(i) = σ and L^(i)_j = 1 − λ*_i (from the last row of H^(i))" → (A·e)_i = b; reason: typo: the appended last row of H^(i) is row i of A, so it constrains bit i of L^(i) = A·e^(i) (same sentence; Fig. 1, PDF 4: "constrains the i-th observable"); there is no j in scope
--   - generalization: appended bit 1 − λ*_i → an arbitrary appended bit b ∈ 𝔽₂; reason: specializes to the paper's claim at b = 1 − λ*_i; the forced runs need b = 1 ⊕ L^(0)_i
--   - generalization: a decoding instance is a syndrome σ ∈ F_2^M with an unobserved fault configuration f, H·f = σ (PDF 2) → every syndrome σ ∈ 𝔽₂^M (no f with H·f = σ required); reason: the statement does not use f; restricted to syndromes σ = H·f it is the paper's claim, and the paper itself considers syndromes inconsistent with the model (footnote 3)
-- source:
--   Wills, Yoder, Chuang, Forced Gap Post-Selection for Quantum LDPC Codes and their Operations, arXiv:2605.20346v2, Methods, Motivating scenario, PDF 3 (modified instance enforces H·e = σ and the flipped i-th bit)

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem

open Matrix

namespace ForcedGapPS.Methods

/-- Methods, Motivating scenario (arXiv:2605.20346v2, PDF 3), stated for an arbitrary appended
bit `b`: a correction `e` is consistent with the modified instance, `H^(i)·e = (σ, b)`, iff
`H·e = σ` and the `i`-th logical bit `(A·e)_i` equals `b` (the last row of `H^(i)` is the
`i`-th row of `A`). The paper's case is `b = 1 - λ*_i`; the forced runs use `b = 1 ⊕ L^(0)_i`. -/
theorem modified_instance_equiv {M N K : ℕ} (D : DecodingProblem M N K) (i : Fin K)
    (σ : Fin M → ZMod 2) (b : ZMod 2) (e : Fin N → ZMod 2) :
    (D.modified i).H *ᵥ e = appendBit σ b ↔ D.H *ᵥ e = σ ∧ (D.A *ᵥ e) i = b := by sorry

end ForcedGapPS.Methods
