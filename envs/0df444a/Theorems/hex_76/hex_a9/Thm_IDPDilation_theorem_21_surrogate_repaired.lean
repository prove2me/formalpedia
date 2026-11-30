-- Prove2me | Theorems.hex_76.hex_a9.Thm_IDPDilation_theorem_21_surrogate_repaired
-- name    : IDPDilation.theorem_21_surrogate_repaired
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:19.322963+00:00
-- url     : https://prove2.me/theorems/76a961e0-ca68-5c53-946b-49def0e926ca
-- title:
--   Repaired surrogate (27): adding the lower bound $L=\sum_j\min(c_j,0)u_j$ to the recession term gives $g(y)=g'(y)$ on feasible $y$
-- statement:
--   Let $X_R,Y_R,b_R,u_R,c_R$ be the data of (26), $y\in\mathbb R^k$, $\alpha\in\mathbb R$ and $\beta\ge0$. Write $v(y)=[b_R;y;u_R]$, let $P$ be the dual polyhedron of (26) and $\operatorname{rec}(P)$ its recession cone, and put
--
--   $$L=\sum_j\min(c_j,0)\,(u_R)_j .$$
--
--   Assume that (26) is feasible at $y$ and that the dual maximum $\max\{v(y)^\top z: z\in P\}$ is attained at a point $z^*\in P$ with $\|z^*\|_\infty\le\alpha$. In the source this is guaranteed by the choice of $\alpha$: every minimal face of $P$ contains such a point. Then
--
--   $$g'(y)=\max\Big\{\max\{v(y)^\top z: z\in P,\ \|z\|_\infty\le\alpha\},\ \ \beta\cdot\max\{v(y)^\top z: z\in\operatorname{rec}(P),\ \|z\|_\infty\le1\}+L\Big\}.$$
--
--   This is the corrected form of the identity "$g(y)=g'(y)$ whenever $g'(y)<\infty$" in the proof of Theorem 21 of [Lig26]. Without the constant $L$ the right-hand side equals $\max\{g'(y),0\}$, as shown by `IDPDilation.theorem_21_surrogate_sign_gap`. With $L$, the recession term contributes only $L\le g'(y)$ on feasible $y$, while on infeasible $y$ it still exceeds $\beta\delta+L$, so the rest of the argument goes through unchanged.
--
--   **Formalization Note** The dual vector is a triple $(z_X,z_Y,z_u)$, norm bounds are coordinatewise, $g'(y)$ is an `EReal` infimum, and the maxima are `sSup` of real sets.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 39, proof of Theorem 21: 'In polynomial time we compute a bound α ≥ 0 … so that any minimal face of P contains a point with ℓ∞-norm bounded by α. Set g(y) = max{ max{v(y)^⊤ z | ‖z‖∞ ≤ α, z ∈ P}, β · max{v(y)^⊤ z | ‖z‖∞ ≤ 1, z ∈ rec(P)} } (27) … Duality shows that if g′(y) < ∞, then g(y) = g′(y).' This statement corrects (27) by the additive constant L (see IDPDilation.theorem_21_surrogate_sign_gap).

import Mathlib

namespace IDPDilation

theorem theorem_21_surrogate_repaired {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR c : Fin nR → ℝ) (y : Fin k → ℝ)
    (α β : ℝ) (hβ : 0 ≤ β)
    (hfeas : ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR)
    (hopt : ∃ (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
      zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c ∧
      (∀ i, |zX i| ≤ α) ∧ (∀ i, |zY i| ≤ α) ∧ (∀ i, |zu i| ≤ α) ∧
      ∀ (zX' : Fin mR → ℝ) (zY' : Fin k → ℝ) (zu' : Fin nR → ℝ), zu' ≤ 0 →
        X.transpose.mulVec zX' + Y.transpose.mulVec zY' + zu' ≤ c →
        bR ⬝ᵥ zX' + y ⬝ᵥ zY' + uR ⬝ᵥ zu' ≤ bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu) :
    sInf {v : EReal | ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR ∧
        v = ((c ⬝ᵥ x : ℝ) : EReal)} =
      ((max (sSup ((fun z : (Fin mR → ℝ) × (Fin k → ℝ) × (Fin nR → ℝ) =>
          bR ⬝ᵥ z.1 + y ⬝ᵥ z.2.1 + uR ⬝ᵥ z.2.2) ''
          {z | z.2.2 ≤ 0 ∧ X.transpose.mulVec z.1 + Y.transpose.mulVec z.2.1 + z.2.2 ≤ c ∧
            (∀ i, |z.1 i| ≤ α) ∧ (∀ i, |z.2.1 i| ≤ α) ∧ (∀ i, |z.2.2 i| ≤ α)}))
        (β * sSup ((fun z : (Fin mR → ℝ) × (Fin k → ℝ) × (Fin nR → ℝ) =>
          bR ⬝ᵥ z.1 + y ⬝ᵥ z.2.1 + uR ⬝ᵥ z.2.2) ''
          {z | z.2.2 ≤ 0 ∧ X.transpose.mulVec z.1 + Y.transpose.mulVec z.2.1 + z.2.2 ≤ 0 ∧
            (∀ i, |z.1 i| ≤ 1) ∧ (∀ i, |z.2.1 i| ≤ 1) ∧ (∀ i, |z.2.2 i| ≤ 1)}) +
          ∑ j, min (c j) 0 * uR j) : ℝ) : EReal) := by sorry

end IDPDilation
