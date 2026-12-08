-- Prove2me | Theorems.hex_8c.hex_40.Thm_TomamichelThesis_AEP_lemma_B_2
-- name    : TomamichelThesis.AEP.lemma_B_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:35:13.885065+00:00
-- url     : https://prove2.me/theorems/8c409cbe-417a-57f6-8625-53a1d5f94be8
-- title:
--   Lemma B.2 — data processing $S_f(A\|B)\le S_f(\mathcal E(A)\|\mathcal E(B))$ for operator concave $f$
-- statement:
--   Let $\mathcal E$ be a TP-CPM and $f:\mathbb R_0^+\to\mathbb R$ continuous and operator concave. Then for all $A,B\in\mathcal P(\mathcal H)$ the quasi-entropies $S_f(A\|B)$ and $S_f(\mathcal E(A)\|\mathcal E(B))$ (limits of Definition 6.1 in $[-\infty,+\infty]$) exist and $S_f(A\|B)\le S_f(\mathcal E(A)\|\mathcal E(B))$.
--
--   Differences from the source:
--   - encoding: S_f(A‖B) ≤ S_f(E(A)‖E(B)) between the quasi-entropies of Definition 6.1 → ∃ L₁ L₂ : EReal, HasQuasiEntropy f A B L₁ ∧ HasQuasiEntropy f (E A) (E B) L₂ ∧ L₁ ≤ L₂; reason: the statement presupposes both limits; existence is asserted, not assumed (for concave f each eigen-term (μ+ξ)f(λ/(μ+ξ)) converges in [−∞, ∞))
--   - encoding: finite-dimensional Hilbert space H, operators L(H), P(H), S=(H), S≤(H) → Matrix ι ι ℂ over a finite index type ι; P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: TP-CPM E ∈ L(L(H), L(H′)) (Definition 2.2) → a ℂ-linear map E : Matrix ι ι ℂ →ₗ Matrix κ κ ℂ with (E ⊗ id_k) positive for every finite auxiliary index type k and tr E(M) = tr M; reason: Definition 2.2 with the thesis standing assumption of finite dimension; same maps
--   - encoding: f operator concave → IsOperatorConcave f: f(tX+(1−t)Y) ≥ t f(X) + (1−t) f(Y) for PSD X, Y of every finite dimension, t ∈ [0,1]; reason: operator concavity on the domain [0, ∞) of f
--   - encoding: lim_{ξ→0} → limit along ξ → 0⁺ (𝓝[>] 0); reason: B + ξ1 is invertible only for ξ > 0
-- source:
--   arXiv:1203.2142v2, Lemma B.2, p. 160

import Mathlib
import Definitions.hex_ee.hex_70.Def_TomamichelThesis_AEP_Basic
import Definitions.hex_d6.hex_76.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

namespace TomamichelThesis.AEP

/-- **Lemma B.2** (Tomamichel, arXiv:1203.2142v2, p. 160, PDF 166). Let `E` be a TP-CPM. Then,
for all f quasi-entropies with `f` operator concave and for all `A, B ∈ P(H)`,
`S_f(A‖B) ≤ S_f(E(A)‖E(B))`.

Both quasi-entropies are asserted to exist as limits in `[−∞, +∞]` (Definition 6.1) and to
satisfy the inequality. -/
theorem lemma_B_2 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hE : IsTPCPM E)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 0)) (hfc : IsOperatorConcave f)
    (A B : Matrix ι ι ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ L₁ L₂ : EReal, HasQuasiEntropy f A B L₁ ∧ HasQuasiEntropy f (E A) (E B) L₂ ∧ L₁ ≤ L₂ := by sorry

end TomamichelThesis.AEP
