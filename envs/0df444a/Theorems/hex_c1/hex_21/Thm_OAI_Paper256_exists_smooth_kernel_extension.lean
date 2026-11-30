-- Prove2me | Theorems.hex_c1.hex_21.Thm_OAI_Paper256_exists_smooth_kernel_extension
-- name    : OAI.Paper256.exists_smooth_kernel_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T19:37:51.080107+00:00
-- url     : https://prove2.me/theorems/c12176e0-aa53-4f2e-9264-c5ec07257143
-- title:
--   Kernel projections of a smooth self-adjoint operator family extend smoothly near some point
-- statement:
--   Let $W$ be a real normed vector space and $\mathcal H$ a finite-dimensional real inner product space, and write $\mathcal L(\mathcal H)$ for the space of linear operators on $\mathcal H$. For an operator $T$ let $\Pi_{\ker T}$ denote the orthogonal projection of $\mathcal H$ onto $\ker T$. Let $S\subseteq W$ be a nonempty set and let $A:W\to\mathcal L(\mathcal H)$ be a $C^\infty$ map such that $A(u)$ is self-adjoint for every $u\in S$.
--
--   **Theorem.** There exist a point $v\in S$, an open set $U\subseteq W$ with $v\in U$, and a map $P:W\to\mathcal L(\mathcal H)$ that is $C^\infty$ on $U$, such that
--   $$
--   P(u)=\Pi_{\ker A(u)}\qquad\text{for all } u\in U\cap S .
--   $$
--
--   The kernel projection $u\mapsto\Pi_{\ker A(u)}$ of a smooth family is in general not even continuous, because the kernel can jump when the rank changes. The theorem says that, near a suitably chosen point of $S$, the kernel projections along $S$ are nevertheless restrictions of a smooth map. This makes it possible to differentiate kernel projections along curves that stay in $S$.
--
--   **Formalization Note** $\mathcal L(\mathcal H)$ is the space `F →L[ℝ] F` of continuous linear maps with its operator norm, smoothness is `ContDiff ℝ ∞` and `ContDiffOn ℝ ∞` (infinitely differentiable), and $\Pi_{\ker A(u)}$ is `(A u).ker.starProjection`. Self-adjointness is required only at points of $S$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/HyperbolicCones/KernelLocal.lean#L14-L66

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
import Definitions.hex_67.hex_0d.Def_OAI_Analysis_HyperbolicCones_SplitFrame
import Definitions.hex_18.hex_53.Def_OAI_Analysis_HyperbolicCones_CongruenceMaps
import Definitions.hex_d6.hex_14.Def_OAI_Analysis_HyperbolicCones_BlockNormalization
import Definitions.hex_87.hex_0f.Def_OAI_Analysis_HyperbolicCones_BlockReduction
import Definitions.hex_a9.hex_34.Def_OAI_Analysis_HyperbolicCones_ScalingAlgebra
import Definitions.hex_cc.hex_fb.Def_OAI_Analysis_HyperbolicCones_FiniteTopology
import Definitions.hex_8e.hex_9d.Def_OAI_Analysis_HyperbolicCones_PencilLimit
import Definitions.hex_cb.hex_36.Def_OAI_Analysis_HyperbolicCones_Coordinates
import Definitions.hex_61.hex_0d.Def_OAI_Analysis_HyperbolicCones_ConeMatrix
import Definitions.hex_e0.hex_c2.Def_OAI_Analysis_HyperbolicCones_GramProjection

open OAI OAI.Paper256
open scoped ContDiff RealInnerProductSpace
open Set ContinuousLinearMap
universe u v

theorem OAI.Paper256.exists_smooth_kernel_extension
    {W : Type u} {F : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (S : Set W) (hne : S.Nonempty) (A : W → F →L[ℝ] F)
    (hA : ContDiff ℝ ∞ A) (hs : ∀ u ∈ S, IsSelfAdjoint (A u)) :
    ∃ v ∈ S, ∃ (U : Set W) (P : W → F →L[ℝ] F),
      IsOpen U ∧ v ∈ U ∧ ContDiffOn ℝ ∞ P U ∧
      ∀ u ∈ U, u ∈ S → P u = (A u).ker.starProjection := by sorry
