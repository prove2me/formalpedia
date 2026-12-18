-- Prove2me | Theorems.hex_b8.hex_9b.Thm_MeasSmoothPA_lemma_12
-- name    : MeasSmoothPA.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:18:51.224594+00:00
-- url     : https://prove2.me/theorems/b89b0e8b-2ed7-50a6-8c7a-a4b15263fbd5
-- title:
--   Lemma 12 — tightened leftover hash lemma for CQ Hermitian operators with the Bures seminorm (85)
-- statement:
--   **Lemma 12 (Tightened leftover hash lemma).** For any classical–quantum Hermitian operator $R_{XE}$, any state $\sigma_E$, and any 2*-universal family of hash functions $f:\mathcal X\to\mathcal Z$,
--   $$\mathbb E_f\Big\|R^f_{ZE}-\frac{\mathbb 1_Z}{|\mathcal Z|}\otimes R_E\Big\|_+\le\frac12\sqrt{|\mathcal Z|-1}\,\|R_{XE}\|_{\mathbb 1_X\otimes\sigma_E},\tag{85}$$
--   where $\|R\|_\sigma=\sqrt{\operatorname{Tr}R\mathcal J_\sigma^{-1}(R)}$, $\mathcal J_\sigma(X)=\frac12(\sigma X+X\sigma)$.
--
--   **Formalization Note** $R_{XE}=\sum_x|x\rangle\langle x|\otimes R_{E,x}$ with every $R_{E,x}$ Hermitian (not necessarily positive). The right side is in $[0,\infty]$ ($+\infty$ off the range of $\mathcal J$).
--
--   Differences from the source:
--   - encoding: classical–quantum Hermitian operator R_XE → blocks R : X → Matrix E E ℂ, each Hermitian, and cqOp R; reason: the same objects (block-diagonal in the classical register)
--   - encoding: a family F of hash functions f : X → Z with a distribution μ_F; 𝔼_f the expectation; |Z| ≥ 1 → HashFamily X Z: a probability vector on all functions X → Z, 𝔼_f g = Σ_f w(f) g(f); Z any finite nonempty type; reason: expectations only depend on the induced distribution on functions (p. 9), and every distribution on functions is induced by a family
--   - encoding: output alphabet Z with |Z| elements → Z : Type with [Fintype Z] [Nonempty Z] (theorem quantifies over all such Z); reason: Lean convention for a finite set of size |Z| ≥ 1
--   - encoding: real-valued expected error compared with a bound that may be +∞ → ENNReal.ofReal of the expected error ≤ a bound in ℝ≥0∞ (0·∞ = 0 only at |Z| = 1, where the left side is 0); reason: avoids truncation of +∞; at |Z| = 1 the left side is 0, so the convention changes no instance
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Lemma 12, p. 24

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures
import Definitions.hex_46.hex_d8.Def_MeasSmoothPA_PrivacyAmp

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Lemma 12** (Tightened leftover hash lemma; Regula–Tomamichel, arXiv:2603.04493v5, Lemma 12,
p. 24). For any classical–quantum Hermitian operator `R_XE = Σ_x |x⟩⟨x| ⊗ R_{E,x}` (each `R_{E,x}`
Hermitian), any state `σ_E` and any 2*-universal family of hash functions `f : X → Z` (`|Z| ≥ 1`):
`𝔼_f ‖R^f_ZE - 𝟙_Z/|Z| ⊗ R_E‖₊ ≤ ½ √(|Z| - 1) ‖R_XE‖_{𝟙_X ⊗ σ_E}` (85), with the Bures seminorm
`‖R‖_σ = √(Tr R 𝒥_σ^{-1}(R))` (`+∞` off `ran 𝒥_σ`). -/
theorem lemma_12 {X E Z : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (R : X → Matrix E E ℂ) (hR : ∀ x, (R x).IsHermitian)
    (σ : Matrix E E ℂ) (hσ : IsState σ)
    (F : HashFamily X Z) (hF : F.IsTwoStarUniversal) :
    ENNReal.ofReal (F.expect fun f => plusNorm (hashDiff f R)) ≤
      ENNReal.ofReal ((1 / 2) * Real.sqrt ((Fintype.card Z : ℝ) - 1)) *
        buresNorm ((1 : Matrix X X ℂ) ⊗ₖ σ) (cqOp R) := by sorry

end MeasSmoothPA
