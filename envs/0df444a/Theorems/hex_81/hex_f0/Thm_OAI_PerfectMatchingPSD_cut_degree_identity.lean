-- Prove2me | Theorems.hex_81.hex_f0.Thm_OAI_PerfectMatchingPSD_cut_degree_identity
-- name    : OAI.PerfectMatchingPSD.cut_degree_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T05:31:35.4447+00:00
-- url     : https://prove2.me/theorems/81f05bd7-dd1a-4ced-b8be-dc23b170a1a6
-- title:
--   Endpoint count of a vertex set in a perfect matching: twice the internal edges plus the crossing edges
-- statement:
--   Let $n\in\mathbb{N}$ and $[n]=\{0,1,\dots,n-1\}$. An edge is a pair $(a,b)\in[n]^2$ with $a<b$, and a perfect matching is a set $M$ of edges such that every vertex of $[n]$ lies in exactly one edge of $M$. An edge $(a,b)$ crosses a set $U\subseteq[n]$ if exactly one of $a$ and $b$ lies in $U$; let $\operatorname{cross}_U(M)$ be the number of edges of $M$ that cross $U$.
--
--   **Theorem.** For every $U\subseteq[n]$ and every perfect matching $M$ of $[n]$,
--   $$|U|=2\,\big|\{(a,b)\in M:\ a\in U\text{ and }b\in U\}\big|+\operatorname{cross}_U(M).$$
--
--   Consequently $\operatorname{cross}_U(M)\le|U|\le n$, and $\operatorname{cross}_U(M)$ has the same parity as $|U|$, so an odd set is crossed by at least one edge of every perfect matching. For the slack matrix of the perfect matching polytope, where the row of an odd set $U$ has slack $\operatorname{cross}_U(M)-1$, this gives the bound $\operatorname{slack}\le n-1$ on odd-set rows, which is used to normalise PSD factorizations.
--
--   **Formalization Note** Edges are the subtype `{p : Fin n × Fin n // p.1 < p.2}`, a perfect matching is a `Finset` of edges whose filter of edges incident to any vertex has cardinality one, and $\operatorname{cross}_U(M)$ is `crossingCount U M`. The identity is an equality of natural numbers.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/FiniteFactorization.lean#L38-L51

import Mathlib
import Definitions.hex_48.hex_0c.Def_MatchingPSD
import Definitions.hex_52.hex_79.Def_OAI_Combinatorics_MatchingPSD_EdgeProducts
import Definitions.hex_f7.hex_d2.Def_OAI_Combinatorics_MatchingPSD_Pairings
import Definitions.hex_b7.hex_44.Def_OAI_Combinatorics_MatchingPSD_RepresentationDimension
import Definitions.hex_71.hex_99.Def_OAI_Combinatorics_MatchingPSD_ColoringCounts
import Definitions.hex_e0.hex_2f.Def_OAI_Combinatorics_MatchingPSD_TransitionMatrices
import Definitions.hex_75.hex_3e.Def_OAI_Combinatorics_MatchingPSD_TensorBounds
import Definitions.hex_32.hex_98.Def_OAI_Combinatorics_MatchingPSD_TypeProbabilities
import Definitions.hex_49.hex_0f.Def_OAI_Combinatorics_MatchingPSD_TableMoments
import Definitions.hex_b8.hex_9e.Def_OAI_Combinatorics_MatchingPSD_IncidenceKernels
import Definitions.hex_d5.hex_45.Def_OAI_Combinatorics_MatchingPSD_MatchingIncidence
import Definitions.hex_e0.hex_1a.Def_OAI_Combinatorics_MatchingPSD_SpectralContraction
import Definitions.hex_b5.hex_31.Def_OAI_Combinatorics_MatchingPSD_EquivariantCompression
import Definitions.hex_c8.hex_c2.Def_OAI_Combinatorics_MatchingPSD_PolynomialSpaces
import Definitions.hex_a2.hex_cb.Def_OAI_Combinatorics_MatchingPSD_FiberAverages
import Definitions.hex_29.hex_cb.Def_OAI_Combinatorics_MatchingPSD_ScalarSmoothing
import Definitions.hex_8c.hex_c8.Def_OAI_Combinatorics_MatchingPSD_EdgeMonomials
import Definitions.hex_7f.hex_9c.Def_OAI_Combinatorics_MatchingPSD_PartialColorings
import Definitions.hex_a5.hex_b0.Def_OAI_Combinatorics_MatchingPSD_TableCoordinates
import Definitions.hex_cd.hex_61.Def_OAI_Combinatorics_MatchingPSD_TablePolynomials
import Definitions.hex_98.hex_ea.Def_OAI_Combinatorics_MatchingPSD_PermutationSmoothing
import Definitions.hex_db.hex_17.Def_OAI_Combinatorics_MatchingPSD_MatchingFibers
import Definitions.hex_8d.hex_68.Def_OAI_Combinatorics_MatchingPSD_GlobalGeometry
import Definitions.hex_53.hex_ed.Def_OAI_Combinatorics_MatchingPSD_AdmissibleTables
import Definitions.hex_22.hex_6b.Def_OAI_Combinatorics_MatchingPSD_CutGeometry
import Definitions.hex_50.hex_4a.Def_OAI_Combinatorics_MatchingPSD_CellAverages
import Definitions.hex_92.hex_ca.Def_OAI_Combinatorics_MatchingPSD_SequentialTests
import Definitions.hex_4c.hex_13.Def_OAI_Combinatorics_MatchingPSD_MatrixAverages
import Definitions.hex_77.hex_a8.Def_OAI_Combinatorics_MatchingPSD_PolynomialInterpolation
import Definitions.hex_38.hex_b4.Def_OAI_Combinatorics_MatchingPSD_MatrixInterpolation
import Definitions.hex_ee.hex_cf.Def_OAI_Combinatorics_MatchingPSD_GoodCells
import Definitions.hex_91.hex_93.Def_OAI_Combinatorics_MatchingPSD_CellDecoder

open OAI OAI.PerfectMatchingPSD
universe u_1 u_2

theorem OAI.PerfectMatchingPSD.cut_degree_identity {n : ℕ} (U : Finset (Fin n)) (M : PerfectMatching n) :
    U.card = 2 * (M.1.filter fun e => e.1.1 ∈ U ∧ e.1.2 ∈ U).card +
      crossingCount U M := by sorry
