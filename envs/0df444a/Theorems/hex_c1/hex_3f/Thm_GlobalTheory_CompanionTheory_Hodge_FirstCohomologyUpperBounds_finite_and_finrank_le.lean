-- Prove2me | Theorems.hex_c1.hex_3f.Thm_GlobalTheory_CompanionTheory_Hodge_FirstCohomologyUpperBounds_finite_and_finrank_le
-- name    : GlobalTheory.CompanionTheory.Hodge.FirstCohomologyUpperBounds.finite_and_finrank_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:50:26.821727+00:00
-- url     : https://prove2.me/theorems/c13f7dbf-8785-5068-bf9f-8c9f68295a7b
-- title:
--   First Cohomology Upper Bounds: finite and finrank le
-- statement:
--   The First Cohomology Upper Bounds construction uses the finite and finrank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteAndFinrankLe.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteAndFinrankLe.lean#L16-L32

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

theorem GlobalTheory.CompanionTheory.Hodge.FirstCohomologyUpperBounds.finite_and_finrank_le {k V : Type} [Field k] [AddCommGroup V] [Module k V] (g : ℕ)
    (h : ∀ x : Fin (g + 1) → V, ¬ LinearIndependent k x) :
    Module.Finite k V ∧ Module.finrank k V ≤ g := by sorry
