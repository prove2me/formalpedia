-- Prove2me | Theorems.hex_88.hex_13.Thm_SheetDecomposition_trdeg_of_arithVar
-- name    : SheetDecomposition.trdeg_of_arithVar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:01:53.308586+00:00
-- url     : https://prove2.me/theorems/8813aecf-917b-500c-9773-3ecb5b372390
-- title:
--   Sheet Decomposition: trdeg of arith Var
-- statement:
--   The Sheet Decomposition construction uses the trdeg of arith Var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ChartMeets.lean#L14-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ChartMeets.lean#L14-L37

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_a8.hex_f5.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsAlg
import Definitions.hex_e7.hex_08.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsPoint
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_0c.hex_de.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar

theorem SheetDecomposition.trdeg_of_arithVar {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {P : Ideal (MRing J)} {n : ℕ}
    (h : IsArithVar P (n + 1)) : Algebra.trdeg ℤ (MRing J ⧸ P) = ((n + Fintype.card K : ℕ) : Cardinal) := by sorry
