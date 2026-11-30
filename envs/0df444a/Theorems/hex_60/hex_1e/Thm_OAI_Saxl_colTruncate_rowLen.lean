-- Prove2me | Theorems.hex_60.hex_1e.Thm_OAI_Saxl_colTruncate_rowLen
-- name    : OAI.Saxl.colTruncate_rowLen
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T00:50:22.492031+00:00
-- url     : https://prove2.me/theorems/601e838d-a3c7-4e03-aa25-e6d15c6168d5
-- title:
--   Row lengths of the first $k$ columns of a Young diagram
-- statement:
--   Let $\mu$ be a Young diagram, viewed as a finite set of cells $(i,j)\in\mathbb{N}^2$ (row $i$, column $j$, both indexed from $0$) that is closed under moving up or to the left, and write $\mu_i$ for the length of row $i$, with $\mu_i=0$ when row $i$ is empty. For $k\in\mathbb{N}$ let $\mu^{[k]}$ be the column truncation of $\mu$, the Young diagram formed by the cells of $\mu$ in the first $k$ columns:
--   $$\mu^{[k]}=\{(i,j)\in\mu: j<k\}.$$
--   Then for every $k\in\mathbb{N}$ and every row index $i\in\mathbb{N}$,
--
--   $$\mu^{[k]}_i=\min(k,\mu_i).$$
--
--   Summing over $i$, the number of cells of $\mu$ in its first $k$ columns is $\sum_i\min(k,\mu_i)$, which is also the sum of the first $k$ column lengths of $\mu$, i.e. the $k$-th partial row sum of the conjugate diagram. This converts partial sums of the conjugate partition into data about the rows of $\mu$, and is the basic input for proving that conjugation reverses the dominance order.
--
--   **Formalization Note** The truncation is `colTruncate μ k`, defined as `(rowTruncate μ.transpose k).transpose`, where `rowTruncate ν k` keeps the cells of `ν` in rows $<k$; row lengths are Mathlib's `YoungDiagram.rowLen`. The identity holds for all $i$, including rows beyond the last row of $\mu$, where both sides are $0$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/DominatedSupport.lean#L19-L32

import Mathlib
import Definitions.hex_01.hex_35.Def_Saxl
import Definitions.hex_f6.hex_4b.Def_OAI_RepresentationTheory_Saxl_Basic
import Definitions.hex_7f.hex_00.Def_OAI_RepresentationTheory_Saxl_Polytabloid
import Definitions.hex_36.hex_a8.Def_OAI_RepresentationTheory_Saxl_SpechtSubmodule
import Definitions.hex_c5.hex_14.Def_OAI_RepresentationTheory_Saxl_SpechtDuality
import Definitions.hex_c4.hex_e4.Def_OAI_RepresentationTheory_Saxl_TableauTransport
import Definitions.hex_57.hex_4b.Def_OAI_RepresentationTheory_Saxl_StaircaseTensor
import Definitions.hex_df.hex_1f.Def_OAI_RepresentationTheory_Saxl_HighProjection
import Definitions.hex_b5.hex_6d.Def_OAI_RepresentationTheory_Saxl_CoordinateSector
import Definitions.hex_e6.hex_04.Def_OAI_RepresentationTheory_Saxl_PositionSplit
import Definitions.hex_1c.hex_54.Def_OAI_RepresentationTheory_Saxl_BandFactorization
import Definitions.hex_93.hex_df.Def_OAI_RepresentationTheory_Saxl_PathAlternation
import Definitions.hex_76.hex_82.Def_OAI_RepresentationTheory_Saxl_BandMatrices
import Definitions.hex_b2.hex_c7.Def_OAI_RepresentationTheory_Saxl_PathContraction
import Definitions.hex_e5.hex_7b.Def_OAI_RepresentationTheory_Saxl_ColumnContraction
import Definitions.hex_c6.hex_51.Def_OAI_RepresentationTheory_Saxl_BandPairing
import Definitions.hex_05.hex_56.Def_OAI_RepresentationTheory_Saxl_CyclicSector
import Definitions.hex_7f.hex_c3.Def_OAI_RepresentationTheory_Saxl_BandSupport
import Definitions.hex_8b.hex_45.Def_OAI_RepresentationTheory_Saxl_ShapeRigidity
import Definitions.hex_3d.hex_b6.Def_OAI_RepresentationTheory_Saxl_SpechtClassification
import Definitions.hex_98.hex_fb.Def_OAI_RepresentationTheory_Saxl_SupportSeparation
import Definitions.hex_41.hex_03.Def_OAI_RepresentationTheory_Saxl_PositionTensor
import Definitions.hex_5b.hex_17.Def_OAI_RepresentationTheory_Saxl_BandOrbit
import Definitions.hex_29.hex_e6.Def_OAI_RepresentationTheory_Saxl_BandGlue
import Definitions.hex_ac.hex_11.Def_OAI_RepresentationTheory_Saxl_SignEquivalence
import Definitions.hex_c0.hex_d2.Def_OAI_RepresentationTheory_Saxl_PieriRestriction
import Definitions.hex_f7.hex_61.Def_OAI_RepresentationTheory_Saxl_StripExtension
import Definitions.hex_4d.hex_95.Def_OAI_RepresentationTheory_Saxl_SizedStrips
import Definitions.hex_b2.hex_f0.Def_OAI_RepresentationTheory_Saxl_HorizontalRemoval
import Definitions.hex_46.hex_b3.Def_OAI_RepresentationTheory_Saxl_YoungRule
import Definitions.hex_7f.hex_2e.Def_OAI_RepresentationTheory_Saxl_CyclicTensor
import Definitions.hex_9a.hex_fe.Def_OAI_RepresentationTheory_Saxl_RepeatedProjection
import Definitions.hex_9f.hex_05.Def_OAI_RepresentationTheory_Saxl_StaircaseSign
import Definitions.hex_f1.hex_aa.Def_OAI_RepresentationTheory_Saxl_DominatedQuotient
import Definitions.hex_c9.hex_e4.Def_OAI_RepresentationTheory_Saxl_DominatedSupport

open OAI OAI.Saxl
open scoped TensorProduct
universe uX uY

theorem OAI.Saxl.colTruncate_rowLen (μ : YoungDiagram) (k i : ℕ) :
    (colTruncate μ k).rowLen i = min k (μ.rowLen i) := by sorry
