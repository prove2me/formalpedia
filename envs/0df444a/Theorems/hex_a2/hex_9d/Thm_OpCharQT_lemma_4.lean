-- Prove2me | Theorems.hex_a2.hex_9d.Thm_OpCharQT_lemma_4
-- name    : OpCharQT.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:05.778533+00:00
-- url     : https://prove2.me/theorems/a29d666b-6d33-5c3f-ae49-6fd1986c6e1c
-- title:
--   Lemma 4: Alice's and Bob's four observables are linearly independent
-- statement:
--   Let $\hat\rho:V_A\to W$ be linear ($W=V_B^*$; equivalently a bilinear form $\rho$ on $V_A\times V_B$), and let $A_0,\dots,A_3\in V_A$ and $B_0,\dots,B_3\in W^*$ satisfy item 1 of Condition 1,
--   $$\hat\rho(A_\nu)(B_\alpha)=(C^{(0)}_{00})_{\nu\alpha}=(M^{(0)})_{\nu\alpha}\qquad(\nu,\alpha\in\mathbb Z_4).$$
--   Then $\{A_\nu\}_{\nu\in\mathbb Z_4}$ is linearly independent, and so is $\{B_\alpha\}_{\alpha\in\mathbb Z_4}$.
--
--   The four observables of each party therefore span a four-dimensional space, which is the dimension of the representation $\varphi$ later identified with the regular representation of $\mathbb Z_2^2$.
--
--   Differences from the source:
--   - generalization: vectors A_ν, B_α of an instance in a GPT satisfying Condition 1 → any linear ρ̂ between arbitrary real vector spaces and any vectors satisfying item 1 of Condition 1; reason: the proof uses only bilinearity of ρ and the matrix C^(0)_00; an instance satisfying Condition 1 satisfies item 1
--   - reading: "(equivalently {B_α})" → linear independence of {B_α} as a second conclusion; reason: the paper asserts both families are independent
--   - encoding: C^(0)_00 → C θ 0 0 for an arbitrary θ; reason: C^(0)_00 = K_00 M^(0) = M^(0) does not depend on θ
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Lemma 4, p. 5

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic

set_option autoImplicit false

namespace OpCharQT

/-- Lemma 4 (arXiv:2610.03694v2, p. 5). If a bilinear form `ρ` (as `ρ̂ : V_A → W`, `W = V_B*`)
and vectors `A₀, …, A₃ ∈ V_A`, `B₀, …, B₃ ∈ W*` reproduce `ρ̂(A_ν)(B_α) = (C⁽⁰⁾₀₀)_{να}`
(Condition 1, item 1), then `{A_ν}` and `{B_α}` are linearly independent. -/
theorem lemma_4 {VA W : Type*} [AddCommGroup VA] [Module ℝ VA] [AddCommGroup W] [Module ℝ W]
    (θ : ℝ) (ρ : VA →ₗ[ℝ] W) (A : Fin 4 → VA) (B : Fin 4 → Module.Dual ℝ W)
    (h : ∀ ν α : Fin 4, B α (ρ (A ν)) = C θ 0 0 ν α) :
    LinearIndependent ℝ A ∧ LinearIndependent ℝ B := by sorry

end OpCharQT
