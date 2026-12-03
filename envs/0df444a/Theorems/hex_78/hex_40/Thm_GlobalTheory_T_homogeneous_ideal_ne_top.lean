-- Prove2me | Theorems.hex_78.hex_40.Thm_GlobalTheory_T_homogeneous_ideal_ne_top
-- name    : GlobalTheory.T.homogeneous_ideal_ne_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:46:02.937688+00:00
-- url     : https://prove2.me/theorems/78401187-1930-5db3-b803-0bbc380c5927
-- title:
--   T: homogeneous ideal ne top
-- statement:
--   The T construction uses the homogeneous ideal ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealNeTopStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealNeTopStatement.lean#L8-L9

import Mathlib
import Definitions.hex_41.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealNeTop
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_11.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealNeTopStatement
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

theorem GlobalTheory.T.homogeneous_ideal_ne_top : ∀ {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ} (i : X ⟶ PSpace K N), Nonempty X → homIdeal i ≠ ⊤ := by sorry
