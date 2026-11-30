-- Prove2me | Theorems.hex_54.hex_7b.Thm_OAI_SeymourSecondNeighborhood_Pruning_augmented_matching_card_le_corners
-- name    : OAI.SeymourSecondNeighborhood.Pruning.augmented_matching_card_le_corners
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T12:36:26.595574+00:00
-- url     : https://prove2.me/theorems/547bce87-c83c-47bd-9df5-fccd524777f3
-- title:
--   An augmented matching with maximum cover parts has at most $|Z|+|H|$ edges
-- statement:
--   Let $r$ be a relation on a finite set $X$, read as a digraph with arcs $x\to y$, and let $R,C\subseteq X\times X$. A pair $\rho\in R$ left-covers $z$ if $\rho_2=z_2$ and $\rho_1\to z_1$. A pair $\gamma\in C$ right-covers $z$ if $\gamma_1=z_1$ and $\gamma_2\to z_2$. $Z=Z(R,C)$ is the set of pairs that are left-covered by $R$ and right-covered by $C$. $\rho\in R$ and $\gamma\in C$ conflict if $\rho_1\to\gamma_1$ and $\gamma_2\to\rho_2$. $H=H(R,C)$ is the set of hub pairs $h$ for which there are $i,j$ with $(h_1,j)\in R$, $(i,h_2)\in C$, $h_1\to i$ and $h_2\to j$. The augmented bipartite graph has left side $R\sqcup Z$ and right side $C\sqcup Z$. Its edges are conflicts from $R$ to $C$ (original edges), left covers from $R$ to the right copy of $Z$ ($\alpha$-edges), and right covers from the left copy of $Z$ to $C$ ($\beta$-edges).
--
--   Let $M$ be a matching of the augmented graph whose $\alpha$-edges form a maximum matching of the left-cover relation and whose $\beta$-edges form a maximum matching of the right-cover relation. Then
--   $$
--   |M|\le|Z|+|H| .
--   $$
--
--   By König's theorem this bounds the minimum vertex cover of the augmented graph. That is the input needed to construct a pruning.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/SecondNeighborhood/AugmentedRankBound.lean#L12-L49

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Tauto
import Definitions.hex_ba.hex_84.Def_SeymourSecondNeighborhood
import Definitions.hex_d0.hex_f5.Def_OAI_Combinatorics_SecondNeighborhood_Basic
import Definitions.hex_4d.hex_5f.Def_OAI_Combinatorics_SecondNeighborhood_ReductionCore
import Definitions.hex_ac.hex_cd.Def_OAI_Combinatorics_SecondNeighborhood_Reindex
import Definitions.hex_27.hex_6e.Def_OAI_Combinatorics_SecondNeighborhood_MinimalCounterexample
import Definitions.hex_71.hex_9b.Def_OAI_Combinatorics_SecondNeighborhood_Deletion
import Definitions.hex_22.hex_43.Def_OAI_Combinatorics_SecondNeighborhood_TransitiveBlowup
import Definitions.hex_1e.hex_f5.Def_OAI_Combinatorics_SecondNeighborhood_PruningDefinitions
import Definitions.hex_6b.hex_6b.Def_OAI_Combinatorics_SecondNeighborhood_Matching
import Definitions.hex_48.hex_d9.Def_OAI_Combinatorics_SecondNeighborhood_AugmentedGraph
import Definitions.hex_7c.hex_11.Def_OAI_Combinatorics_SecondNeighborhood_MatchingAugmented
import Definitions.hex_a7.hex_64.Def_OAI_Combinatorics_SecondNeighborhood_GenericRankMatching
import Definitions.hex_52.hex_22.Def_OAI_Combinatorics_SecondNeighborhood_GenericRank
import Definitions.hex_5f.hex_e8.Def_OAI_Combinatorics_SecondNeighborhood_MatrixMaps
import Definitions.hex_cd.hex_83.Def_OAI_Combinatorics_SecondNeighborhood_KernelRestriction
import Definitions.hex_e8.hex_79.Def_OAI_Combinatorics_SecondNeighborhood_MaxSupportKernel
import Definitions.hex_f2.hex_14.Def_OAI_Combinatorics_SecondNeighborhood_KernelConflict
import Definitions.hex_a3.hex_27.Def_OAI_Combinatorics_SecondNeighborhood_GenericRankCoefficients
import Definitions.hex_7a.hex_02.Def_OAI_Combinatorics_SecondNeighborhood_MatrixMapsPolynomial
import Definitions.hex_3c.hex_99.Def_OAI_Combinatorics_SecondNeighborhood_GenericRankGlobalMinors
import Definitions.hex_d4.hex_07.Def_OAI_Combinatorics_SecondNeighborhood_KernelBasisLifts

open OAI OAI.SeymourSecondNeighborhood OAI.SeymourSecondNeighborhood.Pruning
open Bipartite
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem OAI.SeymourSecondNeighborhood.Pruning.augmented_matching_card_le_corners
    (r : X → X → Prop) (R C : Finset (X × X))
    (M : Finset (LeftVertex r R C × RightVertex r R C))
    (hM : IsMatching (AugmentedEdge r R C) M)
    (hα : IsMaximumMatching (AlphaRelation r R C) (alphaEdges M))
    (hβ : IsMaximumMatching (BetaRelation r R C) (betaEdges M)) :
    M.card ≤ (Z r R C).card + (H r R C).card := by sorry
