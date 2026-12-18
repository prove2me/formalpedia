-- Prove2me | Theorems.hex_9d.hex_c6.Thm_SharpQCap_lemma_S1
-- name    : SharpQCap.lemma_S1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:17.876487+00:00
-- url     : https://prove2.me/theorems/9dc6f30c-1a47-5e4c-a49a-3cc77b0b092e
-- title:
--   Lemma S1 — $\|2^{-n}\sum_xP_x\|_\infty\le\zeta+\sqrt{L\eta}$ from a weight matrix $W$
-- statement:
--   Let $H$ be a complex Hilbert space and $\{P_x\}_{x\in\{0,1\}^n}$ orthogonal projections on $H$; put $A=2^{-n}\sum_xP_x$. Suppose $W\in\mathbb R^{2^n\times2^n}$, indexed by $\{0,1\}^n$, is symmetric with $W\mathbf 1=\mathbf 1$, $\|W-U\|_\infty\le\zeta$ ($U_{xy}=2^{-n}$), $\sum_y|W_{xy}|\le L$ for every $x$, and $W_{xy}\ne0\Rightarrow\|P_xP_y\|_\infty\le\eta$. Then
--   $$\|A\|_\infty\le\zeta+\sqrt{L\eta}.$$
--
--   Differences from the source:
--   - reading: projections on a Hilbert space → orthogonal projections (IsStarProjection: self-adjoint idempotents) on an arbitrary complex Hilbert space; reason: the proof uses 0 ≤ A ≤ I and ‖H‖₁ = Tr H, which hold for orthogonal projections; the P_x of (S6) are orthogonal
--   - encoding: {0,1}ⁿ and ‖W − U‖_∞ → Fin n → Bool; the operator norm of W − U on Euclidean ℝ^{2ⁿ}; reason: Lean convention; same objects
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Lemma S1, p. 12

import Mathlib
import Definitions.hex_4c.hex_de.Def_SharpQCap_Boolean

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Lemma S1, p. 12:
"Let `{P_x}_{x∈{0,1}ⁿ}` be projections on a Hilbert space and `A := 2^{−n} ∑_x P_x`. Suppose there
is a real symmetric matrix `W ∈ ℝ^{2ⁿ×2ⁿ}`, indexed by `{0,1}ⁿ`, with `W1 = 1`, `‖W − U‖_∞ ≤ ζ`,
`max_x ∑_y |W_{xy}| ≤ L` (S9), and such that `W_{xy} ≠ 0` implies `‖P_x P_y‖_∞ ≤ η`. Then
`‖A‖_∞ ≤ ζ + √(Lη)` (S10)."

Projections are orthogonal projections (`IsStarProjection`: self-adjoint idempotents) on an
arbitrary complex Hilbert space `H`; `‖·‖_∞` is the operator norm (for `W − U` on `ℝ^{2ⁿ}`).
-/

open Matrix

namespace SharpQCap

/-- **Lemma S1.** Average of projections with controlled pairwise overlaps on the support of a
weight matrix `W`: `‖2^{−n} ∑_x P_x‖ ≤ ζ + √(Lη)`. -/
theorem lemma_S1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (n : ℕ) (P : (Fin n → Bool) → H →L[ℂ] H) (hP : ∀ x, IsStarProjection (P x))
    (W : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) (ζ L η : ℝ) (hWsymm : W.IsSymm)
    (hW1 : W *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hζ : opNormR (W - Umat n) ≤ ζ)
    (hL : ∀ x, ∑ y, |W x y| ≤ L) (hη : ∀ x y, W x y ≠ 0 → ‖P x * P y‖ ≤ η) :
    ‖((2 : ℂ) ^ n)⁻¹ • ∑ x, P x‖ ≤ ζ + Real.sqrt (L * η) := by sorry

end SharpQCap
