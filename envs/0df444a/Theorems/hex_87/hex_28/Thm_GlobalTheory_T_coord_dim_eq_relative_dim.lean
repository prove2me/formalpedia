-- Prove2me | Theorems.hex_87.hex_28.Thm_GlobalTheory_T_coord_dim_eq_relative_dim
-- name    : GlobalTheory.T.coord_dim_eq_relative_dim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:53:35.114322+00:00
-- url     : https://prove2.me/theorems/8728553b-f1a7-5758-bac3-80df2f0c75bd
-- title:
--   T: coord dim eq relative dim
-- statement:
--   The T construction uses the coord dim eq relative dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoordDimEqRelativeDimStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoordDimEqRelativeDimStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d1.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordDimEqRelativeDim
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_ba.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordDimEqRelativeDimStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coord_dim_eq_relative_dim : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) [SmoothOfRelativeDimension n q] {V : X.Opens}, (V : Set X).Nonempty → ∀ {m : ℕ} (c : Coord q V m), m = n := by sorry
