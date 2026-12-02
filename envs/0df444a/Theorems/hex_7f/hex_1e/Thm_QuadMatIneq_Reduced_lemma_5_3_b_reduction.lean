-- Prove2me | Theorems.hex_7f.hex_1e.Thm_QuadMatIneq_Reduced_lemma_5_3_b_reduction
-- name    : QuadMatIneq.Reduced.lemma_5_3_b_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:25:21.796778+00:00
-- url     : https://prove2.me/theorems/7f1ea3c3-65fb-5128-bf77-da050c4f7dbc
-- title:
--   Theorem 5.3(b), reduction step: $\exists L$ with (5.6) $\iff$ (5.11a) and (5.11b)
-- statement:
--   Let $\Phi\in\boldsymbol\Pi_{n,T}$ (so $\Phi$ is symmetric, $\Phi_{22}\le 0$, $\Phi\,|\,\Phi_{22}\ge0$ and $\ker\Phi_{22}\subseteq\ker\Phi_{12}$), let $X=[x(0)\ \cdots\ x(T)]\in\mathbb R^{n\times(T+1)}$ and $U_-\in\mathbb R^{m\times T}$ be data, with $X_-$, $X_+$ the first and last $T$ columns of $X$. Put $\Theta=\Phi_{12}+X_+\Phi_{22}$ and $V=\begin{bmatrix}X_-\\ U_-\end{bmatrix}$.
--
--   Assume in addition that $\Phi_{22}<0$ and $\operatorname{rank}V=n+m$, and let $P>0$. Then there exists $L\in\mathbb R^{m\times n}$ such that
--
--   $$\begin{bmatrix}P&0&0&0\\0&-P&-L^\top&0\\0&-L&0&L\\0&0&L^\top&P\end{bmatrix}-\begin{bmatrix}I&X_+\\0&-X_-\\0&-U_-\\0&0\end{bmatrix}\Phi\begin{bmatrix}I&X_+\\0&-X_-\\0&-U_-\\0&0\end{bmatrix}^\top>0\qquad(5.6)$$
--
--   if and only if both
--
--   $$P-[I\ X_+]\Phi[I\ X_+]^\top+\Theta V^\top\big(V\Phi_{22}V^\top\big)^{-1}V\Theta^\top>0\qquad(5.11a)$$
--
--   and
--
--   $$\begin{bmatrix}P&0\\0&-P\end{bmatrix}-\begin{bmatrix}I&X_+\\0&-X_-\end{bmatrix}\Phi\begin{bmatrix}I&X_+\\0&-X_-\end{bmatrix}^\top>0.\qquad(5.11b)$$
--
--   This is the strict counterpart, used in the proof of Theorem 5.3(b), of the reduction of (5.5) to (5.9). Combined with Theorem 5.1(b) it reduces the strict LMI (5.6) in $(P,L)$ to the strict LMI (5.11) in $P$ alone.
--
--   **Formalization Note** $A>0$ is `PosDef` (which includes symmetry); the inverse in (5.11a) is Mathlib's matrix inverse, applied to the invertible matrix $V\Phi_{22}V^\top$.
-- source:
--   H. J. van Waarde, M. K. Camlibel, J. Eising, H. L. Trentelman, Quadratic matrix inequalities with applications to data-based control, arXiv:2203.12959v3, https://arxiv.org/abs/2203.12959v3, pp. 21-22, proof of Theorem 5.3

import Mathlib
import Definitions.hex_b4.hex_79.Def_QuadMatIneq_Reduced_QMI
import Definitions.hex_aa.hex_23.Def_QuadMatIneq_Reduced_Data
open Matrix

namespace QuadMatIneq.Reduced
theorem lemma_5_3_b_reduction {n m T : ℕ} (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (Um : Matrix (Fin m) (Fin T) ℝ) (hΦ : InPi Φ)
    (hR : (-Φ.toBlocks₂₂).PosDef)
    (hrank : (Matrix.fromRows (QuadMatIneq.Stabilization.Xminus X) Um).rank = n + m)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) :
    (∃ L : Matrix (Fin m) (Fin n) ℝ, (QuadMatIneq.Stabilization.lmi56 Φ X Um P L).PosDef) ↔
      (lmi511a Φ X Um P).PosDef ∧ (lmi511b Φ X P).PosDef := by sorry
end QuadMatIneq.Reduced
