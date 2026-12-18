-- Prove2me | Theorems.hex_ac.hex_72.Thm_CoupledMinMaxHardness_lemma_D_10
-- name    : CoupledMinMaxHardness.lemma_D_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:35.128975+00:00
-- url     : https://prove2.me/theorems/ac72f7b5-fdee-5f70-ae2b-566918ef3f95
-- title:
--   Lemma D.10 (corrected: ∥F∥ ≤ √d, η ≤ 1, |A(z)ᵢⱼ| ≤ 1) — the color-0 vertex satisfies v₀ ∈ Q^ν(v₀) when γ + √dω ≤ ν
-- statement:
--   In the setting of Lemma D.9, assume moreover $|A(z)_{ij}|\le1$ for all $z\in[0,1]^d$ and all entries, and $\gamma+\sqrt d\,\omega\le\nu$. Then $v_0\in Q^\nu(v_0)$.
--
--   Differences from the source:
--   - reading: the QuasiVI instance of the construction has 'Lipschitzness constant L > 0' (p. 39) while Problem 8 names G for F and L for A, b → F, A and b are all L-Lipschitz (Promise L L); reason: the proof uses L as the Lipschitz constant of F ('z ↦ Φ_η(z̃, z) is √d(L + η)-Lipschitz', p. 40)
--   - correction: no bound on F beyond Lipschitz continuity (Problem 8) → added premise ∥F(z)∥ ≤ √d for z ∈ [0,1]^d; reason: the proof uses it ('∥F(z)∥ ≤ √d', pp. 37, 40); without it the bound fails for a large multiple of F; excluded: operators with ∥F(z)∥ > √d somewhere on the cube, which the membership reduction removes by rescaling F and ϵ
--   - correction: η > 0 arbitrary in the construction (p. 39) → added premise η ≤ 1; reason: the step Φ_η(z̄ᵢ, v₀) ≤ Φ_η(z₀, v₀) + ℓ (p. 41) needs 4Lµd^{3/2}(1+η)/γ ≤ 8Lµd^{3/2}/γ, i.e. η ≤ 1; Lemma D.12 always takes η ≤ 1; excluded: η > 1
--   - correction: A : [0,1]^d → ℝ^{n×d} (Problem 8) → added premise |A(z)ᵢⱼ| ≤ 1 for z ∈ [0,1]^d; reason: the proof's step A(v₀)v₀ ≤ b(v₀) + γ1 + √d∥z₀ − v₀∥1 (p. 42) needs rows of Euclidean norm ≤ √d; the appendix takes A with values in [0,1]^{n×d} (p. 34, Lemma D.4); excluded: matrices with an entry of absolute value > 1, which the membership reduction removes by rescaling rows of A, b and ν
--   - encoding: a panchromatic simplex of the Kuhn triangulation with cubelets of side µ, vertices numbered by color → vertices v = w ∘ σ of a simplex w₀, …, w_d with w_j = µk + µ∑_{l<j} e_{π(l)} in [0,1]^d, for k ∈ ℕ^d, permutations π, σ; reason: the Coxeter-Freudenthal-Kuhn simplices of p. 38 written explicitly
--   - correction: Problems 8-9: b : R^n → R^d and Q^ν(z̃) = {z : A(z̃)z ≤ b(z̃) + ν1_d} → b : [0,1]^d → R^n and ν1 with 1 ∈ R^n; reason: the printed types are inconsistent with A(z̃)z ∈ R^n; the proofs of Proposition B.2 (p. 34) and Lemma D.4 (p. 36) use b : [0,1]^d → R^n; only ill-typed data are excluded
--   - generalization: η, µ, γ satisfying both construction inequalities of p. 39 → only γ + √dω ≤ ν is assumed; the bound √d(1 + η)ω + d√dω/γ ≤ ϵ is not; reason: the proof (p. 42) uses only γ + √dω ≤ ν; the source setting is a special case
-- source:
--   arXiv:2411.03248v3, Lemma D.10, p. 42

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI
import Definitions.hex_83.hex_eb.Def_CoupledMinMaxHardness_Sperner

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Lemma D.10** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma D.10,
p. 42). "It holds v₀ ∈ Q^ν(v₀)."

The parameters satisfy the construction inequality `γ + √d ω ≤ ν` (p. 39).

**Formalization Note** Setting and premises of Lemma D.9, plus the entry bound `|A(z)ᵢⱼ| ≤ 1` on the
cube, used by the proof ("A(v₀)v₀ ≤ b(v₀) + γ1 + √d∥z₀ − v₀∥1", p. 42, needs every row of `A(v₀)` to
have Euclidean norm at most `√d`; the appendix takes `A : [0,1]^d → [0,1]^{n×d}`, Lemma D.4 and
p. 34). Problem 8 itself allows any real matrix. The second construction inequality of p. 39
(the bound by `ϵ`) is not assumed (generalization). -/
theorem lemma_D_10 {d n : ℕ} (P : QVIFun d n) (L : ℝ) (hP : P.Promise L L)
    (hF : ∀ z ∈ cube d, nrm (P.F z) ≤ Real.sqrt d)
    (hA : ∀ z ∈ cube d, ∀ i j, |P.A z i j| ≤ 1) (ν η μ γ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hineq : γ + Real.sqrt d * omegaP d L η μ γ ≤ ν)
    (v : Fin (d + 1) → Fin d → ℝ) (hv : IsColoredKuhnSimplex μ v)
    (hpan : IsPanchromatic P γ η v) :
    v 0 ∈ P.Q ν (v 0) := by sorry

end CoupledMinMaxHardness
