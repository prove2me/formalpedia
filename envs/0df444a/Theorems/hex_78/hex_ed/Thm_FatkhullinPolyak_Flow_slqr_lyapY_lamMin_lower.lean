-- Prove2me | Theorems.hex_78.hex_ed.Thm_FatkhullinPolyak_Flow_slqr_lyapY_lamMin_lower
-- name    : FatkhullinPolyak.Flow.slqr_lyapY_lamMin_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:38:43.250591+00:00
-- url     : https://prove2.me/theorems/78eddfd6-a677-43e4-bc46-b9f666e3c6d9
-- title:
--   Lower bound $\lambda_1(Y(K))\ge \lambda_1(\Sigma)/(4D)$ on $\mathcal S_0$ (state feedback)
-- statement:
--   Consider state feedback ($C=I$) with $B\neq0$ and $Q,R,\Sigma\succ0$, let $K_0\in\mathcal S$ and put
--
--   $$D=\|A\|+\frac{\|B\|^2f_S(K_0)}{\lambda_1(\Sigma)\lambda_1(R)} .$$
--
--   For every $K\in\mathcal S_0=\{K\in\mathcal S:f_S(K)\le f_S(K_0)\}$, the solution $Y=Y(K)$ of $A_KY+YA_K^\top+\Sigma=0$ is positive definite and
--
--   $$\lambda_1(\Sigma)\le 4D\,\lambda_1(Y(K)).$$
--
--   This combines two steps of the paper: $\lambda_1(Y)\ge\lambda_1(\Sigma)/(2\|A_K\|)\ge\lambda_1(\Sigma)/(2(\|A\|+\|B\|\|K\|_F))$ (Lemma A.5 / (B.2), as used in the proof of Lemma C.1) and the gain bound (C.8) of Lemma C.3, $\|K\|_F\le 2\|B\|f_S(K)/(\lambda_1(\Sigma)\lambda_1(R))+\|A\|/\|B\|$, which gives $\|A\|+\|B\|\|K\|_F\le 2D$ on $\mathcal S_0$. It is the eigenvalue estimate behind the constant $\mu$ of (3.11).
--
--   **Formalization Note** $\|\cdot\|$ is the spectral norm $\sqrt{\lambda_{\max}(M^\top M)}$ and $\lambda_1$ the smallest eigenvalue, as in the platform definitions `specNorm` and `lamMin`.
-- source:
--   Fatkhullin, Polyak, Optimizing Static Linear Feedback: Gradient Method, arXiv:2004.09875v2, p. 17-18, proof of Lemma C.1 (bound lambda_1(Y) >= lambda_1(Sigma)/(2(||A||+||B|| ||K||_F))) and Lemma C.3, eq. (C.8)

import Mathlib
import Definitions.hex_f0.hex_7d.Def_FatkhullinPolyak_Flow_LQR
import Definitions.hex_8a.hex_5c.Def_FatkhullinPolyak_Flow_LPLConstant

namespace FatkhullinPolyak.Flow

open Matrix

theorem slqr_lyapY_lamMin_lower {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C = 1)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hSig : Sig.PosDef) (hB : B ≠ 0)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (hK₀ : K₀ ∈ stabSet A B C)
    (K : Matrix (Fin m) (Fin n) ℝ) (hK : K ∈ sublevel A B C Q R Sig K₀) :
    (lyapY A B C Sig K).PosDef ∧
      lamMin Sig ≤
        4 * (specNorm A + specNorm B ^ 2 * cost A B C Q R Sig K₀ / (lamMin Sig * lamMin R)) *
          lamMin (lyapY A B C Sig K) := by sorry

end FatkhullinPolyak.Flow
