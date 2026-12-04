-- Prove2me | Theorems.hex_c0.hex_5b.Thm_InvariantEKF_lie_chart_bch_update
-- name    : InvariantEKF.lie_chart_bch_update
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-03T18:11:48.710489+00:00
-- url     : https://prove2.me/theorems/c05b952a-5d61-57f0-917a-29b870b23675
-- title:
--   Local exponential chart, BCH remainder, and IEKF innovation linearization
-- statement:
--   Let $G \subset \mathrm{GL}_N(\mathbb{R})$ be a matrix Lie group with Lie algebra isomorphism $\mathcal{L}_{\mathfrak{g}} : \mathbb{R}^d \to \mathfrak{g}$ and exponential map $\exp(\xi) = \exp_m(\mathcal{L}_{\mathfrak{g}}(\xi))$, and let $d^1, \dots, d^K \in \mathbb{R}^N$ be known observation vectors with linearized observation matrix $H \in \mathbb{R}^{KN \times d}$. Then:
--
--   1. **Local exponential chart and norm comparability:** There exist constants $r_G, C_{\log}, C_{\exp} > 0$ such that every $\eta \in G$ with $\|\eta - I\|_F < r_G$ admits a coordinate $\xi \in \mathbb{R}^d$ satisfying $\exp(\xi) = \eta$ and $\|\xi\| \le C_{\log}\|\eta - I\|_F$, and every $\xi \in \mathbb{R}^d$ with $\|\xi\| < 1$ satisfies $\|\exp(\xi) - I\|_F \le C_{\exp}\|\xi\|$.
--   2. **Uniform quadratic IEKF update remainder (BCH and innovation linearization):** For any gain bound $M_L > 0$, there exist $r_{\mathrm{upd}}, C_r > 0$ such that for every $\chi \in G$, every $\xi \in \mathbb{R}^d$ with $\|\xi\| < r_{\mathrm{upd}}$, and every gain matrix $L_n \in \mathbb{R}^{d \times KN}$ with $\|L_n\|_F \le M_L$, the updated invariant error after a left- or right-IEKF measurement update from $\hat{\chi} = \chi \exp(\xi)$ (or $\exp(\xi)\chi$) equals $\exp(\xi')$ for some $\xi' \in \mathbb{R}^d$ satisfying
--   $$\|\xi' - (I - L_n H)\xi\| \le C_r \|\xi\|^2.$$
-- source:
--   Barrau and Bonnabel, The invariant extended Kalman filter as a stable observer, arXiv:1410.1465v4 (2015), Appendix A (p. 25), Section 3.3 (pp. 10-12), and Appendix C, proof of Lemma 5 (p. 28)

import Mathlib
import Definitions.hex_68.hex_7e.Def_InvariantEKF_Basic

open MeasureTheory Matrix Filter Topology

namespace InvariantEKF

theorem lie_chart_bch_update {N d K : ℕ} (left : Bool)
    (G : Set (Matrix (Fin N) (Fin N) ℝ)) (hG : IsMatrixLieGroup G)
    (L : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ) (hL : IsLieAlgebraCoords G L)
    (dvec : Fin K → Fin N → ℝ) :
    (∃ rG Clog Cexp : ℝ, 0 < rG ∧ 0 < Clog ∧ 0 < Cexp ∧
      (∀ η ∈ G, frob (η - 1) < rG → ∃ ξ : Fin d → ℝ, expG L ξ = η ∧ ‖ξ‖ ≤ Clog * frob (η - 1)) ∧
      (∀ ξ : Fin d → ℝ, ‖ξ‖ < 1 → frob (expG L ξ - 1) ≤ Cexp * ‖ξ‖)) ∧
    (∀ ML : ℝ, 0 < ML → ∃ rupd Cr : ℝ, 0 < rupd ∧ 0 < Cr ∧
      ∀ (χ : Matrix (Fin N) (Fin N) ℝ), χ ∈ G →
        ∀ (ξ : Fin d → ℝ), ‖ξ‖ < rupd →
          ∀ (Ln : Matrix (Fin d) (Fin K × Fin N) ℝ), frob Ln ≤ ML →
            ∃ ξ' : Fin d → ℝ,
              invError left χ
                (iekfUpdate left L (perturbed left L χ ξ)
                  (Ln *ᵥ innovation left dvec (perturbed left L χ ξ)
                    (fun i => obsY left χ (dvec i)))) = expG L ξ' ∧
              ‖ξ' - (1 - Ln * obsH left L dvec) *ᵥ ξ‖ ≤ Cr * ‖ξ‖ ^ 2) := by sorry

end InvariantEKF
