-- Prove2me | Theorems.hex_c2.hex_40.Thm_HarrowThesis_WignerEckart_eq_7_22
-- name    : HarrowThesis.WignerEckart.eq_7_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:17:09.093499+00:00
-- url     : https://prove2.me/theorems/c2400dab-62a7-554a-a1f8-f987e0bdc3b1
-- title:
--   Eq. (7.22) — $\mathrm{Hom}(Q^d_\mu,Q^d_\lambda)\cong_{U_d}\bigoplus_\nu Q^d_\nu\otimes\mathrm{Hom}(Q^d_\mu\otimes Q^d_\nu,Q^d_\lambda)^{U_d}$ (corrected: $\nu$ over all dominant weights of $U_d$)
-- statement:
--   Let $d\ge1$ and $\mu,\lambda\in\mathbb Z^d_{++}$. Let $U_d$ act on $\mathrm{Hom}(Q^d_\mu,Q^d_\lambda)$ by $T\mapsto q_\lambda(U)\,T\,q_\mu(U)^{-1}$. Then, as $U_d$-representations,
--   $$\mathrm{Hom}(Q^d_\mu,Q^d_\lambda)\;\cong_{U_d}\;\bigoplus_{\nu}Q^d_\nu\otimes\mathrm{Hom}(Q^d_\mu\otimes Q^d_\nu,Q^d_\lambda)^{U_d},$$
--   where $\nu$ runs over all dominant weights $\nu\in\mathbb Z^d$, $\nu_1\ge\dots\ge\nu_d$ (the labels of all irreps of $U_d$, $Q^d_\nu:=\det^{\nu_d}\otimes Q^d_{\nu-\nu_d(1,\dots,1)}$), and $U_d$ acts on the first tensor factor of each summand only.
--
--   Differences from the source:
--   - correction: the sum is over ν ∈ ℤ^d_{++} (ν_d ≥ 0) → the sum is over all dominant weights ν ∈ ℤ^d, ν_1 ≥ … ≥ ν_d (DominantWeight d), Q^d_ν = det^{ν_d} ⊗ Q^d_{ν − ν_d(1,…,1)}; reason: false as printed: for d = 1, μ = (1), λ = (0), Hom(Q_μ, Q_λ) is the one-dimensional representation U ↦ U^{-1}, while for every ν ∈ ℤ^1_{++} the scalar U acts on Q_μ ⊗ Q_ν by U^{1+ν_1} and on Q_λ trivially, so Hom(Q_μ ⊗ Q_ν, Q_λ)^{U_1} = 0 and the printed right-hand side is 0 (the same happens for every d with |μ| > |λ|); the derivation starts from Eq. (5.3), p. 117, whose sum is over all irreps Ĝ, and Hom(A,B) ≅ A* ⊗ B contains non-polynomial irreps; summing over all irreps repairs it. Excluded cases: none (the printed polynomial summands are all still present)
--   - encoding: dominant weight ν ∈ ℤ^d → a triple (n, p, k) with p a shape of n boxes and at most d − 1 rows and k = ν_d ∈ ℤ, plus the hypothesis 1 ≤ d; reason: for d ≥ 1 this is a bijection onto the dominant weights, so each irrep appears exactly once; U_d acts on ℂ^d with d ≥ 1 throughout the thesis
--   - encoding: ≅_{U_d}; q_μ(U)^{-1}; Q^d_λ → a linear isomorphism intertwining the two actions (RepIso); q_μ(U^{-1}); the published Young-image Schur module; reason: the definition of ≅ on p. 116 (an equivalence of representations); q_μ is a representation so q_μ(U)^{-1} = q_μ(U^{-1}); same instances
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (7.22), p. 149

import Mathlib
import Definitions.hex_1d.hex_70.Def_HarrowThesis_WignerEckart_Basic

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HarrowThesis.WignerEckart

open QAlgorithms.Schur
open scoped TensorProduct DirectSum

/-- Harrow, arXiv:quant-ph/0512255v1, Eq. (7.22), p. 149 (corrected: `ν` ranges over all
dominant weights of `U_d`, not only `ℤ^d_{++}`). For polynomial irreps `Q^d_μ`, `Q^d_λ`,
`Hom(Q^d_μ, Q^d_λ)` with the action `T ↦ q_λ(U) T q_μ(U)^{-1}` is isomorphic, as a
`U_d`-representation, to `⨁_ν Q^d_ν ⊗ Hom(Q^d_μ ⊗ Q^d_ν, Q^d_λ)^{U_d}`, `U_d` acting on the
first factor of each summand; `ν` runs over every irrep of `U_d` (`DominantWeight d`). -/
theorem eq_7_22 {d : ℕ} (hd : 1 ≤ d) {m l : ℕ} (mu : Partition d m) (lam : Partition d l) :
    RepIso
      (directSumAction (Vi := fun nu : DominantWeight d =>
          ratModule nu ⊗[ℂ]
            ↥(Intertwiners (fun U => TensorProduct.map (polyRep mu U) (ratRep nu U))
              (polyRep lam)))
        (fun nu U => TensorProduct.map (ratRep nu U) LinearMap.id))
      (homAction mu lam) := by sorry

end HarrowThesis.WignerEckart
