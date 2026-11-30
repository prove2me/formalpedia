-- Prove2me | Theorems.hex_cf.hex_81.Thm_OAI_PerfectMatchingPSD_slackAffine_vertex
-- name    : OAI.PerfectMatchingPSD.slackAffine_vertex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T14:24:29.573446+00:00
-- url     : https://prove2.me/theorems/cf81248b-cfa4-4837-9913-ee3465b23752
-- title:
--   The affine slack functions evaluate to the slacks at matching vertices
-- statement:
--   For an even $n$, an edge is a pair $(u,v)$ of vertices of $\{0,\dots,n-1\}$ with $u<v$, and a perfect matching is a set of edges covering every vertex exactly once. The rows of the slack matrix are the edges $e$ and the odd cuts $U\subseteq\{0,\dots,n-1\}$ with $|U|$ odd. The slack of a matching $M$ is $[e\in M]$ for an edge row and $|\{e\in M:e\text{ crosses }U\}|-1$ for an odd-cut row. Let $\sigma_i$ be the affine slack function of row $i$: $\sigma_e(x)=x_e$ and $\sigma_U(x)=\sum_{e\text{ crosses }U}x_e-1$. Let $\chi^M$ be the indicator vector of the perfect matching $M$. Then
--   $$
--   \sigma_i(\chi^M)=\operatorname{slack}(i,M).
--   $$
--
--   So the slack matrix is the matrix of the facet-defining affine functions evaluated at the vertices. This lets the affine geometry of a lift be compared with the combinatorial slack matrix.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/AffineSlacks.lean#L19-L38

import Mathlib
import Definitions.hex_0e.hex_90.Def_MatchingAffineLift
import Definitions.hex_93.hex_b2.Def_OAI_Combinatorics_MatchingPSD_PSDEvaluation
import Definitions.hex_74.hex_ec.Def_OAI_Combinatorics_MatchingPSD_Model
import Definitions.hex_81.hex_20.Def_OAI_Combinatorics_MatchingPSD_EdgeProducts__MatchingAffineLift
import Definitions.hex_b4.hex_e8.Def_OAI_Combinatorics_MatchingPSD_Pairings__MatchingAffineLift
import Definitions.hex_90.hex_a6.Def_OAI_Combinatorics_MatchingPSD_RepresentationDimension__MatchingAffineLift
import Definitions.hex_33.hex_14.Def_OAI_Combinatorics_MatchingPSD_ColoringCounts__MatchingAffineLift
import Definitions.hex_58.hex_9b.Def_OAI_Combinatorics_MatchingPSD_TransitionMatrices__MatchingAffineLift
import Definitions.hex_dd.hex_a1.Def_OAI_Combinatorics_MatchingPSD_TensorBounds__MatchingAffineLift
import Definitions.hex_eb.hex_8c.Def_OAI_Combinatorics_MatchingPSD_TypeProbabilities__MatchingAffineLift
import Definitions.hex_e6.hex_2b.Def_OAI_Combinatorics_MatchingPSD_TableMoments__MatchingAffineLift
import Definitions.hex_c4.hex_8c.Def_OAI_Combinatorics_MatchingPSD_IncidenceKernels__MatchingAffineLift
import Definitions.hex_12.hex_e7.Def_OAI_Combinatorics_MatchingPSD_MatchingIncidence__MatchingAffineLift
import Definitions.hex_3f.hex_66.Def_OAI_Combinatorics_MatchingPSD_SpectralContraction__MatchingAffineLift
import Definitions.hex_24.hex_7f.Def_OAI_Combinatorics_MatchingPSD_EquivariantCompression__MatchingAffineLift
import Definitions.hex_58.hex_8b.Def_OAI_Combinatorics_MatchingPSD_PolynomialSpaces__MatchingAffineLift
import Definitions.hex_7f.hex_42.Def_OAI_Combinatorics_MatchingPSD_FiberAverages__MatchingAffineLift
import Definitions.hex_10.hex_37.Def_OAI_Combinatorics_MatchingPSD_ScalarSmoothing__MatchingAffineLift
import Definitions.hex_6e.hex_5b.Def_OAI_Combinatorics_MatchingPSD_EdgeMonomials__MatchingAffineLift
import Definitions.hex_82.hex_52.Def_OAI_Combinatorics_MatchingPSD_PartialColorings__MatchingAffineLift
import Definitions.hex_05.hex_6d.Def_OAI_Combinatorics_MatchingPSD_TableCoordinates__MatchingAffineLift
import Definitions.hex_a2.hex_05.Def_OAI_Combinatorics_MatchingPSD_TablePolynomials__MatchingAffineLift
import Definitions.hex_e9.hex_62.Def_OAI_Combinatorics_MatchingPSD_PermutationSmoothing__MatchingAffineLift
import Definitions.hex_88.hex_f6.Def_OAI_Combinatorics_MatchingPSD_MatchingFibers__MatchingAffineLift
import Definitions.hex_59.hex_75.Def_OAI_Combinatorics_MatchingPSD_GlobalGeometry__MatchingAffineLift
import Definitions.hex_a1.hex_cb.Def_OAI_Combinatorics_MatchingPSD_AdmissibleTables__MatchingAffineLift
import Definitions.hex_20.hex_eb.Def_OAI_Combinatorics_MatchingPSD_CutGeometry__MatchingAffineLift
import Definitions.hex_8a.hex_d4.Def_OAI_Combinatorics_MatchingPSD_CellAverages__MatchingAffineLift
import Definitions.hex_60.hex_f4.Def_OAI_Combinatorics_MatchingPSD_SequentialTests__MatchingAffineLift
import Definitions.hex_b8.hex_b3.Def_OAI_Combinatorics_MatchingPSD_MatrixAverages__MatchingAffineLift
import Definitions.hex_99.hex_91.Def_OAI_Combinatorics_MatchingPSD_PolynomialInterpolation__MatchingAffineLift
import Definitions.hex_50.hex_01.Def_OAI_Combinatorics_MatchingPSD_MatrixInterpolation__MatchingAffineLift
import Definitions.hex_dc.hex_a0.Def_OAI_Combinatorics_MatchingPSD_GoodCells__MatchingAffineLift
import Definitions.hex_f8.hex_eb.Def_OAI_Combinatorics_MatchingPSD_CellDecoder__MatchingAffineLift
import Definitions.hex_df.hex_4c.Def_OAI_Combinatorics_MatchingPSD_AffineSlacks

open OAI OAI.PerfectMatchingPSD
open MatchingSmoothing Finset Matrix
open scoped BigOperators

theorem OAI.PerfectMatchingPSD.slackAffine_vertex {n : ℕ} (i : Row n) (M : PerfectMatching n) :
    slackAffine i (matchingPoint M) = slack i M := by sorry
