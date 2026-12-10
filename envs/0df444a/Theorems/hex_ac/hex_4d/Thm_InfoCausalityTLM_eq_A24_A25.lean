-- Prove2me | Theorems.hex_ac.hex_4d.Thm_InfoCausalityTLM_eq_A24_A25
-- name    : InfoCausalityTLM.eq_A24_A25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:30.304959+00:00
-- url     : https://prove2.me/theorems/ac4d51c6-634e-5d0b-928c-b8dad6d9bf11
-- title:
--   Eqs. (A24)–(A25) — (A23) for all $\kappa$ ⟺ the matrix (A24) is PSD ⟺ the determinant condition (A25)
-- statement:
--   Let $P$ be a binary non-signaling box with non-deterministic marginals and let $\varepsilon\in(-1,1)$. Put
--
--   $$
--   M=\begin{pmatrix}\frac{1+\varepsilon}{1-\varepsilon}(1-D_{0,0}^2)+1-D_{0,1}^2 & D_{0,1}D_{1,1}-D_{0,0}D_{1,0}\\[2pt] D_{0,1}D_{1,1}-D_{0,0}D_{1,0} & \frac{1-\varepsilon}{1+\varepsilon}(1-D_{1,0}^2)+1-D_{1,1}^2\end{pmatrix}.
--   $$
--
--   Then (i) the inequality (A23) holds for all $\kappa_0,\kappa_1\in\mathbb R$ if and only if $M$ is positive semidefinite (A24); (ii) both diagonal entries of $M$ are non-negative; (iii) $M$ is positive semidefinite if and only if
--
--   $$
--   (D_{0,0}D_{1,0}-D_{0,1}D_{1,1})^2\le\Big(\tfrac{1+\varepsilon}{1-\varepsilon}(1-D_{0,0}^2)+1-D_{0,1}^2\Big)\Big(\tfrac{1-\varepsilon}{1+\varepsilon}(1-D_{1,0}^2)+1-D_{1,1}^2\Big).\qquad(A25)
--   $$
--
--   Differences from the source:
--   - reading: $\varepsilon\in[-1,1]$ of (5) → $\varepsilon\in(-1,1)$; reason: the entries of (A24) contain $1/(1-\varepsilon)$ and $1/(1+\varepsilon)$, and the step from (A23) to (A24) divides by $(1-\varepsilon^2)/4$; the paper uses an interior $\varepsilon$ from (A26)
--   - reading: "for arbitrary $k_0,k_1\in\mathbb R$" → for all $\kappa_0,\kappa_1\in\mathbb R$; reason: $k_0,k_1$ are the $\kappa_0,\kappa_1$ of (A23)
--   - encoding: correlators $D_{x,y}$ of a box → hypothesis $|\langle a_x\rangle|<1$, $|\langle b_y\rangle|<1$; reason: nondegeneracy condition that excludes only the boxes where (4) is undefined; on this domain $D_{x,y}$ is a correlation coefficient of the law $P(a,b\mid x,y)$, so $|D_{x,y}|\le1$ (Cauchy–Schwarz), behind the non-negativity of the diagonal
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, Eqs. (A24)–(A25), p. 8

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box

namespace InfoCausalityTLM

/-- Gachechiladze and Miklin, arXiv:2609.10508v1, Eqs. (A24)–(A25), p. 8: for a non-signaling box
with non-deterministic marginals and `ε ∈ (−1, 1)`, with
`M = [[(1+ε)/(1−ε)(1 − D²_{0,0}) + 1 − D²_{0,1}, D_{0,1}D_{1,1} − D_{0,0}D_{1,0}],
      [D_{0,1}D_{1,1} − D_{0,0}D_{1,0}, (1−ε)/(1+ε)(1 − D²_{1,0}) + 1 − D²_{1,1}]]`:
(i) the condition (A23) for arbitrary `κ₀, κ₁ ∈ ℝ` holds iff `M` is positive semidefinite (A24);
(ii) both diagonal entries of `M` are non-negative; (iii) `M` is positive semidefinite iff
`(D_{0,0}D_{1,0} − D_{0,1}D_{1,1})² ≤ M₀₀ · M₁₁` (A25). -/
theorem eq_A24_A25 (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P)
    (ε : ℝ) (hε0 : -1 < ε) (hε1 : ε < 1) :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(1 + ε) / (1 - ε) * (1 - D P 0 0 ^ 2) + 1 - D P 0 1 ^ 2,
          D P 0 1 * D P 1 1 - D P 0 0 * D P 1 0;
         D P 0 1 * D P 1 1 - D P 0 0 * D P 1 0,
          (1 - ε) / (1 + ε) * (1 - D P 1 0 ^ 2) + 1 - D P 1 1 ^ 2]
    ((∀ κ₀ κ₁ : ℝ,
        κ₀ ^ 2 * (D P 0 0 ^ 2 * ((1 + ε) / 2) ^ 2 + D P 0 1 ^ 2 * ((1 - ε ^ 2) / 4)
            - (1 + ε) / 2)
          + κ₁ ^ 2 * (D P 1 0 ^ 2 * ((1 - ε) / 2) ^ 2 + D P 1 1 ^ 2 * ((1 - ε ^ 2) / 4)
            - (1 - ε) / 2)
          + 2 * κ₀ * κ₁ * ((1 - ε ^ 2) / 4) * (D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1) ≤ 0)
        ↔ M.PosSemidef) ∧
    (0 ≤ M 0 0 ∧ 0 ≤ M 1 1) ∧
    (M.PosSemidef ↔
      (D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1) ^ 2 ≤
        ((1 + ε) / (1 - ε) * (1 - D P 0 0 ^ 2) + 1 - D P 0 1 ^ 2) *
          ((1 - ε) / (1 + ε) * (1 - D P 1 0 ^ 2) + 1 - D P 1 1 ^ 2)) := by sorry

end InfoCausalityTLM
