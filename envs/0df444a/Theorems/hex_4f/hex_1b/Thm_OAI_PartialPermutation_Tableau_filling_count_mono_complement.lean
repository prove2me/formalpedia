-- Prove2me | Theorems.hex_4f.hex_1b.Thm_OAI_PartialPermutation_Tableau_filling_count_mono_complement
-- name    : OAI.PartialPermutation.Tableau.filling_count_mono_complement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T20:37:56.295525+00:00
-- url     : https://prove2.me/theorems/4f1b18e9-39c6-494f-9181-323dff009a75
-- title:
--   Removing a lower set does not increase the number of linear extensions
-- statement:
--   Let $\alpha$ be a finite partially ordered set. A *standard filling* of $\alpha$ (a linear extension) is a bijection $e:\alpha\to\{0,1,\dots,|\alpha|-1\}$ that is strictly increasing: $a<b$ implies $e(a)<e(b)$. Write $\mathcal{E}(\alpha)$ for the number of standard fillings of $\alpha$. Let $P\subseteq\alpha$ be a *lower set*, i.e. $a\le b$ and $b\in P$ imply $a\in P$, and give the complement $\alpha\setminus P$ the order induced from $\alpha$. Then
--
--   $$
--   \mathcal{E}(\alpha\setminus P)\le\mathcal{E}(\alpha).
--   $$
--
--   For the cells of a Young diagram, ordered componentwise, standard fillings are exactly standard Young tableaux. The statement therefore says that deleting a down-closed set of cells, such as an initial segment of the first row, produces a skew shape with no more standard tableaux than the original diagram; it is used to transfer lower bounds from such skew shapes to the diagram itself.
--
--   **Formalization Note** $P$ is a decidable predicate with `IsLowerSet {a | P a}`, the complement is the subtype `{a // ¬P a}`, and `StandardFilling α` consists of equivalences `α ≃ Fin (Fintype.card α)` that are `StrictMono`; $\mathcal{E}$ is `Fintype.card (StandardFilling _)`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/PartialPermutation/FillingExtensions.lean#L75-L88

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

open OAI OAI.PartialPermutation OAI.PartialPermutation.Tableau
open Finset
variable {α β : Type*} [Fintype α] [PartialOrder α] [Fintype β] [PartialOrder β]

theorem OAI.PartialPermutation.Tableau.filling_count_mono_complement (P : α → Prop) [DecidablePred P]
    (hP : IsLowerSet {a | P a}) :
    Fintype.card (StandardFilling {a // ¬P a}) ≤ Fintype.card (StandardFilling α) := by sorry
