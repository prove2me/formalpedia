-- Prove2me | Theorems.hex_b0.hex_fc.Thm_OAI_Paper256_posSemidef_norm_threshold
-- name    : OAI.Paper256.posSemidef_norm_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T19:44:18.395375+00:00
-- url     : https://prove2.me/theorems/b0fc76c0-bdd5-456c-ad1b-1eb5eec2b2a3
-- title:
--   For positive semidefinite $A$, $rI-A\succeq0$ holds exactly when $\|A\|\le r$
-- statement:
--   Let $n\ge1$, let $A\in\mathbb{R}^{n\times n}$ be positive semidefinite (symmetric with $x^{\mathsf T}Ax\ge0$ for all $x\in\mathbb{R}^n$), and let $r\in\mathbb{R}$. Write $\|A\|=\max_{\|x\|=1}\|Ax\|$ for the operator norm of $A$ induced by the Euclidean norm (the spectral norm). Then
--   $$
--   rI_n-A\succeq0\quad\Longleftrightarrow\quad\|A\|\le r .
--   $$
--
--   For positive semidefinite $A$ the spectral norm is the largest eigenvalue, so the theorem says that $\|A\|$ is the smallest scalar $r$ with $A\preceq rI_n$. It is a convenient way to convert matrix inequalities of the form $A\preceq rI$ into operator-norm bounds and back.
--
--   **Formalization Note** The assumption $n\ge1$ is the instance `[NeZero n]`. It is needed: for $n=0$ one has $\|A\|=0$, while $rI-A\succeq0$ holds for every $r$. The norm is the scoped instance `Matrix.Norms.L2Operator`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/HyperbolicCones/NormThreshold.lean#L22-L35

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
import Definitions.hex_e3.hex_1e.Def_OAI_Analysis_HyperbolicCones_KernelSmooth
import Definitions.hex_ff.hex_71.Def_OAI_Analysis_HyperbolicCones_TangentBasic

open OAI OAI.Paper256
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix

theorem OAI.Paper256.posSemidef_norm_threshold {n : ℕ} [NeZero n] (A : Mat n ℝ)
    (hA : A.PosSemidef) (r : ℝ) :
    (r • (1 : Mat n ℝ) - A).PosSemidef ↔ ‖A‖ ≤ r := by sorry
