-- Prove2me | Theorems.hex_6b.hex_92.Thm_GlobalTheory_CompanionTheory_Hodge_FirstCohomologyUpperBounds_h1Le
-- name    : GlobalTheory.CompanionTheory.Hodge.FirstCohomologyUpperBounds.h1Le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T10:46:40.237031+00:00
-- url     : https://prove2.me/theorems/6b92c687-60c6-52ad-81ab-35e79e026387
-- title:
--   First Cohomology Upper Bounds: h1 Le
-- statement:
--   The First Cohomology Upper Bounds construction uses the h1 Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteAndFinrankLe.lean#L34-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteAndFinrankLe.lean#L34-L50

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_5c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeOfBijective
import Definitions.hex_03.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteAndFinrankLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.FirstCohomologyUpperBounds

theorem GlobalTheory.CompanionTheory.Hodge.FirstCohomologyUpperBounds.h1Le : DescentSt → LowSt → SteinSt → VanSt → HopfSt → HopfLeSt → PositivityTheory.ObstructionTrivialLocus.H1StructureDimLe := by sorry
