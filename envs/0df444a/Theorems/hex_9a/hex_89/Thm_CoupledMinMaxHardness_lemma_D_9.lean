-- Prove2me | Theorems.hex_9a.hex_89.Thm_CoupledMinMaxHardness_lemma_D_9
-- name    : CoupledMinMaxHardness.lemma_D_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:04.928785+00:00
-- url     : https://prove2.me/theorems/9a89aafa-063e-5538-a543-0c8336a5f57b
-- title:
--   Lemma D.9 (corrected: ∥F∥ ≤ √d and η ≤ 1) — the color-0 vertex v₀ of a panchromatic simplex satisfies ∥z₀ − v₀∥ ≤ ω
-- statement:
--   In the setting of Lemma D.8, assume moreover that the simplex is panchromatic for the coloring induced by $p_{\gamma,\eta}$: $(p_{\gamma,\eta}(v_0)-v_0)_i\ge0$ for all $i\in[d]$ and $(p_{\gamma,\eta}(v_i)-v_i)_i\le0$ for every $i\in[d]$. Then $\|z_0-v_0\|\le\omega=\sqrt d(\mu+\kappa+\sqrt{2\ell/\eta})$, where $z_0=p_{\gamma,\eta}(v_0)$.
--
--   Differences from the source:
--   - reading: the QuasiVI instance of the construction has 'Lipschitzness constant L > 0' (p. 39) while Problem 8 names G for F and L for A, b → F, A and b are all L-Lipschitz (Promise L L); reason: the proof uses L as the Lipschitz constant of F ('z ↦ Φ_η(z̃, z) is √d(L + η)-Lipschitz', p. 40)
--   - correction: no bound on F beyond Lipschitz continuity (Problem 8) → added premise ∥F(z)∥ ≤ √d for z ∈ [0,1]^d; reason: the proof uses it ('∥F(z)∥ ≤ √d', pp. 37, 40); without it the bound fails for a large multiple of F; excluded: operators with ∥F(z)∥ > √d somewhere on the cube, which the membership reduction removes by rescaling F and ϵ
--   - correction: η > 0 arbitrary in the construction (p. 39) → added premise η ≤ 1; reason: the step Φ_η(z̄ᵢ, v₀) ≤ Φ_η(z₀, v₀) + ℓ (p. 41) needs 4Lµd^{3/2}(1+η)/γ ≤ 8Lµd^{3/2}/γ, i.e. η ≤ 1; Lemma D.12 always takes η ≤ 1; excluded: η > 1
--   - encoding: a panchromatic simplex of the Kuhn triangulation with cubelets of side µ, vertices numbered by color → vertices v = w ∘ σ of a simplex w₀, …, w_d with w_j = µk + µ∑_{l<j} e_{π(l)} in [0,1]^d, for k ∈ ℕ^d, permutations π, σ; reason: the Coxeter-Freudenthal-Kuhn simplices of p. 38 written explicitly
--   - correction: Problems 8-9: b : R^n → R^d and Q^ν(z̃) = {z : A(z̃)z ≤ b(z̃) + ν1_d} → b : [0,1]^d → R^n and ν1 with 1 ∈ R^n; reason: the printed types are inconsistent with A(z̃)z ∈ R^n; the proofs of Proposition B.2 (p. 34) and Lemma D.4 (p. 36) use b : [0,1]^d → R^n; only ill-typed data are excluded
--   - generalization: η, µ, γ satisfying the construction inequalities γ + √dω ≤ ν and √d(1 + η)ω + d√dω/γ ≤ ϵ (p. 39) → any γ > 0 and 0 < η ≤ 1, without the construction inequalities; reason: the proof (p. 41) uses only Lemma D.8 and the coloring; the source setting is a special case
-- source:
--   arXiv:2411.03248v3, Lemma D.9, p. 41

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI
import Definitions.hex_83.hex_eb.Def_CoupledMinMaxHardness_Sperner

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Lemma D.9** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma D.9,
p. 41). "It holds that ∥z₀ − v₀∥ ≤ ω."

Here `v₀, …, v_d` is a panchromatic simplex of the Kuhn triangulation of side `µ` for the coloring
induced by `p_{γ,η}` (`(p_{γ,η}(v₀) − v₀)ᵢ ≥ 0` for all `i`, `(p_{γ,η}(vᵢ) − vᵢ)ᵢ ≤ 0`),
`z₀ = p_{γ,η}(v₀)` and `ω = √d(µ + κ + √(2ℓ/η))` (p. 39).

**Formalization Note** Same setting and added premises (`∥F(z)∥ ≤ √d` on the cube, `η ≤ 1`) as
Lemma D.8, on which the proof relies. The construction inequalities of p. 39 are not assumed
(generalization). -/
theorem lemma_D_9 {d n : ℕ} (P : QVIFun d n) (L : ℝ) (hP : P.Promise L L)
    (hF : ∀ z ∈ cube d, nrm (P.F z) ≤ Real.sqrt d) (η μ γ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (v : Fin (d + 1) → Fin d → ℝ) (hv : IsColoredKuhnSimplex μ v)
    (hpan : IsPanchromatic P γ η v) :
    nrm (sel P γ η (v 0) - v 0) ≤ omegaP d L η μ γ := by sorry

end CoupledMinMaxHardness
