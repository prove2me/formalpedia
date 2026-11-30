-- Prove2me | Theorems.hex_85.hex_a0.Thm_OAI_PartialPermutation_Tableau_row_interleaving_lower_bound
-- name    : OAI.PartialPermutation.Tableau.row_interleaving_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T20:39:12.224442+00:00
-- url     : https://prove2.me/theorems/85a0238d-0e2d-41e0-9dc0-8f39cccc0261
-- title:
--   A binomial lower bound for standard Young tableaux from the first two rows
-- statement:
--   Let $\mu$ be a Young diagram with $n$ cells, and let $\lambda_1\ge\lambda_2$ be the lengths of its first and second rows, with $\lambda_2=0$ if $\mu$ has at most one row. Order the cells componentwise (a cell precedes another if it is weakly above and weakly to the left), and let $f^\mu$ be the number of standard Young tableaux of shape $\mu$, that is, of bijections from the cells of $\mu$ to $\{0,1,\dots,n-1\}$ that increase strictly along every row and down every column. Then
--
--   $$
--   \binom{n-\lambda_2}{n-\lambda_1}\le f^\mu .
--   $$
--
--   Here $n-\lambda_1$ is the number of cells below the first row. Since $f^\mu$ is the degree of the irreducible representation of the symmetric group $S_n$ indexed by $\mu$, this is a lower bound for that degree in terms of $n$ and the first two rows; it is the basic estimate from which the binomial bounds in terms of the first row and of the deficit are derived.
--
--   **Formalization Note** Rows are indexed from $0$ in Lean: $\lambda_1$ is `μ.rowLen 0`, $\lambda_2$ is `μ.rowLen 1`, and $n$ is `μ.cells.card`. The subtractions are natural-number subtractions; they do not truncate because $\lambda_2\le\lambda_1\le n$. $f^\mu$ is `standardCount μ`, the number of `StandardFilling`s of the cell poset `μ.cells`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/PartialPermutation/RowBounds.lean#L65-L89

import Mathlib
import Definitions.hex_f9.hex_4b.Def_PartialPermutation
import Definitions.hex_cd.hex_e2.Def_OAI_RepresentationTheory_PartialPermutation_SchurAverage
import Definitions.hex_91.hex_3a.Def_OAI_RepresentationTheory_PartialPermutation_ModuleTransport
import Definitions.hex_be.hex_43.Def_OAI_RepresentationTheory_PartialPermutation_Components
import Definitions.hex_d8.hex_7d.Def_OAI_RepresentationTheory_PartialPermutation_CentralKernels
import Definitions.hex_23.hex_eb.Def_OAI_RepresentationTheory_PartialPermutation_CompleteKernels
import Definitions.hex_2b.hex_d6.Def_OAI_RepresentationTheory_PartialPermutation_RegularRepresentation
import Definitions.hex_2a.hex_30.Def_OAI_RepresentationTheory_PartialPermutation_Plancherel
import Definitions.hex_1d.hex_d3.Def_OAI_RepresentationTheory_PartialPermutation_TrivialRepresentation
import Definitions.hex_dd.hex_22.Def_OAI_RepresentationTheory_PartialPermutation_ConvolutionKernels
import Definitions.hex_57.hex_91.Def_OAI_RepresentationTheory_PartialPermutation_ComponentGeometry
import Definitions.hex_03.hex_05.Def_OAI_RepresentationTheory_PartialPermutation_SmallKernels
import Definitions.hex_30.hex_f6.Def_OAI_RepresentationTheory_PartialPermutation_ProjectionCovers
import Definitions.hex_e9.hex_32.Def_OAI_RepresentationTheory_PartialPermutation_Restriction
import Definitions.hex_53.hex_a3.Def_OAI_RepresentationTheory_PartialPermutation_IsotypicMatrices
import Definitions.hex_ec.hex_93.Def_OAI_RepresentationTheory_PartialPermutation_IsotypicKernels
import Definitions.hex_93.hex_db.Def_OAI_RepresentationTheory_PartialPermutation_Equivalences
import Definitions.hex_7a.hex_2f.Def_OAI_RepresentationTheory_PartialPermutation_SymmetricTransfer
import Definitions.hex_c9.hex_3b.Def_OAI_RepresentationTheory_PartialPermutation_StandardTableaux
import Definitions.hex_e7.hex_1f.Def_OAI_RepresentationTheory_PartialPermutation_RankFillings
import Definitions.hex_68.hex_1a.Def_OAI_RepresentationTheory_PartialPermutation_DiagonalBounds
import Definitions.hex_40.hex_49.Def_OAI_RepresentationTheory_PartialPermutation_FillingExtensions
import Definitions.hex_a0.hex_c4.Def_OAI_RepresentationTheory_PartialPermutation_Interleavings
import Definitions.hex_2b.hex_6a.Def_OAI_RepresentationTheory_PartialPermutation_RowBounds

open OAI OAI.PartialPermutation OAI.PartialPermutation.Tableau
open Finset

theorem OAI.PartialPermutation.Tableau.row_interleaving_lower_bound (μ : YoungDiagram) :
    (μ.cells.card-μ.rowLen 1).choose (μ.cells.card-μ.rowLen 0) ≤ standardCount μ := by sorry
