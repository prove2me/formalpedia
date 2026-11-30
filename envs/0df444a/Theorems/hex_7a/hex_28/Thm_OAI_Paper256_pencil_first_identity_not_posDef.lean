-- Prove2me | Theorems.hex_7a.hex_28.Thm_OAI_Paper256_pencil_first_identity_not_posDef
-- name    : OAI.Paper256.pencil_first_identity_not_posDef
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T19:11:46.80625+00:00
-- url     : https://prove2.me/theorems/7a284e0b-0b3a-41e5-adbc-61ae17ac4621
-- title:
--   In a spectrahedral representation with product zero slice, the first partial map is not positive definite at the identity
-- statement:
--   Write $\mathrm{Sym}_k$ for the real vector space of symmetric $k\times k$ real matrices. For a symmetric matrix $M$ write $M\succeq0$ if $M$ is positive semidefinite ($v^\top Mv\ge0$ for all real vectors $v$) and $M\succ0$ if it is positive definite ($v^\top Mv>0$ for all $v\neq0$). Let $\mathcal A=\mathrm{Sym}_4\times\mathrm{Sym}_4\times\mathbb{R}^3$, with points written $(X,Z,y)$. For a linear map $L:\mathcal A\to\mathrm{Sym}_m$ write its three partial maps
--   $$L_1(X)=L(X,0,0),\qquad L_2(Z)=L(0,Z,0),\qquad L_3(y)=L(0,0,y),$$
--   so that $L(X,Z,y)=L_1(X)+L_2(Z)+L_3(y)$. A linear map between spaces of symmetric matrices is called *positive* if it sends positive semidefinite matrices to positive semidefinite matrices.
--
--   Let $K\subseteq\mathcal A$ and let $L:\mathcal A\to\mathrm{Sym}_m$ be linear. Assume that (i) $L$ represents $K$, i.e. $K=\{x\in\mathcal A:L(x)\succeq0\}$, and (ii) the slice of $K$ at $y=0$ is a product of positive semidefinite cones: for all $X,Z\in\mathrm{Sym}_4$, $(X,Z,0)\in K$ if and only if $X\succeq0$ and $Z\succeq0$. Then
--   $$L_1(I_4)\not\succ0,$$
--   that is, $L_1(I_4)$ is not positive definite.
--
--   Together with the companion result $L_1(I_4)\neq0$, this shows that the positive semidefinite matrix $L_1(I_4)$ has both positive and zero eigenvalues. That is exactly what is needed to split a putative spectrahedral representation of the hyperbolicity cone in $\mathcal A$ into two nontrivial diagonal blocks.
--
--   **Formalization Note** Points of $\mathcal A$ (the type `Ambient`) are pairs `((X, Z), y)`, and $L_1,L_2$ are `pencilFirst L` and `pencilSecond L`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/HyperbolicCones/SplitBasic.lean#L68-L89

import Mathlib
import Definitions.hex_41.hex_a9.Def_HyperbolicCones
import Definitions.hex_62.hex_c7.Def_OAI_Analysis_HyperbolicCones_Model
import Definitions.hex_e1.hex_12.Def_OAI_Analysis_HyperbolicCones_MatrixBasic
import Definitions.hex_7c.hex_b8.Def_OAI_Analysis_HyperbolicCones_MatrixLinear
import Definitions.hex_34.hex_75.Def_OAI_Analysis_HyperbolicCones_PencilConjugation
import Definitions.hex_29.hex_4d.Def_OAI_Analysis_HyperbolicCones_PencilBlocks
import Definitions.hex_b3.hex_f5.Def_OAI_Analysis_HyperbolicCones_RawBlocks
import Definitions.hex_a2.hex_4b.Def_OAI_Analysis_HyperbolicCones_KernelSpectrum
import Definitions.hex_a8.hex_8b.Def_OAI_Analysis_HyperbolicCones_PencilTopology
import Definitions.hex_db.hex_eb.Def_OAI_Analysis_HyperbolicCones_SplitBasic

open OAI OAI.Paper256
open Set Matrix
open scoped Matrix.Norms.L2Operator

theorem OAI.Paper256.pencil_first_identity_not_posDef {m : ℕ} (K : Set Ambient)
    (L : Ambient →ₗ[ℝ] Sym m) (hrep : K = {x | (L x : Mat m ℝ).PosSemidef})
    (hzero : ∀ X Z : Sym 4, ((X, Z), (0 : Fin 3 → ℝ)) ∈ K ↔
      (X : Mat 4 ℝ).PosSemidef ∧ (Z : Mat 4 ℝ).PosSemidef) :
    ¬ (pencilFirst L 1 : Mat m ℝ).PosDef := by sorry
