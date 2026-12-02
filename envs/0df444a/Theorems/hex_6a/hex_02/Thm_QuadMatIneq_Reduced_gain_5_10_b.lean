-- Prove2me | Theorems.hex_6a.hex_02.Thm_QuadMatIneq_Reduced_gain_5_10_b
-- name    : QuadMatIneq.Reduced.gain_5_10_b
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:25:19.969071+00:00
-- url     : https://prove2.me/theorems/6a02462f-b35e-572b-86c7-718d7b8d01c3
-- title:
--   Theorem 5.3(b): the explicit gain (5.10) makes the strict LMI (5.6) feasible with $L=KP$
-- statement:
--   Let $\Phi\in\boldsymbol\Pi_{n,T}$ (so $\Phi$ is symmetric, $\Phi_{22}\le 0$, $\Phi\,|\,\Phi_{22}\ge0$ and $\ker\Phi_{22}\subseteq\ker\Phi_{12}$), let $X=[x(0)\ \cdots\ x(T)]\in\mathbb R^{n\times(T+1)}$ and $U_-\in\mathbb R^{m\times T}$ be data, with $X_-$, $X_+$ the first and last $T$ columns of $X$. Put $\Theta=\Phi_{12}+X_+\Phi_{22}$ and $V=\begin{bmatrix}X_-\\ U_-\end{bmatrix}$.
--
--   Assume in addition that $\Phi_{22}<0$ and $\operatorname{rank}V=n+m$. Let $P>0$ satisfy (5.11a) and (5.11b), set $\Gamma=P-[I\ X_+]\Phi[I\ X_+]^\top$ and
--
--   $$K=\big(U_-(\Phi_{22}+\Theta^\top\Gamma^\dagger\Theta)X_-^\top\big)\big(X_-(\Phi_{22}+\Theta^\top\Gamma^\dagger\Theta)X_-^\top\big)^\dagger .\qquad(5.10)$$
--
--   Then $L=KP$ satisfies the strict LMI (5.6) of Theorem 5.1:
--
--   $$\begin{bmatrix}P&0&0&0\\0&-P&-L^\top&0\\0&-L&0&L\\0&0&L^\top&P\end{bmatrix}-\begin{bmatrix}I&X_+\\0&-X_-\\0&-U_-\\0&0\end{bmatrix}\Phi\begin{bmatrix}I&X_+\\0&-X_-\\0&-U_-\\0&0\end{bmatrix}^\top>0 .$$
--
--   This is the controller construction in the proof of Theorem 5.3(b): by Theorem 5.1, $K=LP^{-1}$ is then a stabilizing gain for every system consistent with the data.
--
--   **Formalization Note** The gain is `gain510 Φ X Um (GammaB Φ X P)`; $\dagger$ is the Moore–Penrose pseudo-inverse `pinv`.
-- source:
--   H. J. van Waarde, M. K. Camlibel, J. Eising, H. L. Trentelman, Quadratic matrix inequalities with applications to data-based control, arXiv:2203.12959v3, https://arxiv.org/abs/2203.12959v3, pp. 21-22, proof of Theorem 5.3

import Mathlib
import Definitions.hex_b4.hex_79.Def_QuadMatIneq_Reduced_QMI
import Definitions.hex_aa.hex_23.Def_QuadMatIneq_Reduced_Data
open Matrix

namespace QuadMatIneq.Reduced
theorem gain_5_10_b {n m T : ℕ} (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (Um : Matrix (Fin m) (Fin T) ℝ) (hΦ : InPi Φ)
    (hR : (-Φ.toBlocks₂₂).PosDef)
    (hrank : (Matrix.fromRows (QuadMatIneq.Stabilization.Xminus X) Um).rank = n + m)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (ha : (lmi511a Φ X Um P).PosDef) (hb : (lmi511b Φ X P).PosDef) :
    (QuadMatIneq.Stabilization.lmi56 Φ X Um P (gain510 Φ X Um (GammaB Φ X P) * P)).PosDef := by sorry
end QuadMatIneq.Reduced
