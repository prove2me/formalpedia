-- Prove2me | Theorems.hex_82.hex_e9.Thm_SquareStatements_antisymmetry_transposition_factor
-- name    : SquareStatements.antisymmetry_transposition_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:50:33.785868+00:00
-- url     : https://prove2.me/theorems/82e97bbe-6405-54ed-b714-324cce85f13f
-- title:
--   Square Statements: antisymmetry transposition factor
-- statement:
--   The Square Statements construction uses the antisymmetry transposition factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/AntisymmetryTranspositionFactor.lean#L11-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/AntisymmetryTranspositionFactor.lean#L11-L68

import Definitions.hex_5f.hex_4c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryFibreSquares
import Definitions.hex_54.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_EvalRhoAntisymDeltaNe
import Definitions.hex_5f.hex_9d.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryTranspositionFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open SquareStatements

theorem SquareStatements.antisymmetry_transposition_factor : AntisymmetryFibreSquares := by sorry
