-- Prove2me | Theorems.hex_9d.hex_30.Thm_SquareStatements_Sing_isValueAt_valAt_of_regAt
-- name    : SquareStatements.Sing.isValueAt_valAt_of_regAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:55:55.074001+00:00
-- url     : https://prove2.me/theorems/9d30d9c9-4daf-516d-8e1a-5fdec51841bd
-- title:
--   Sing: is Value At val At of reg At
-- statement:
--   The Sing construction uses the is Value At val At of reg At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/IsValueAtValAtOfRegAt.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/IsValueAtValAtOfRegAt.lean#L16-L32

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_a2.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingRegularPushStatement
import Definitions.hex_e5.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingCoordsReindexedStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_37.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_IsValueAtValAtOfRegAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SquareStatements SquareStatements.Sing
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree (valAt IsValueAt)

theorem SquareStatements.Sing.isValueAt_valAt_of_regAt {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
    {x : (Σ k, J k) → Ω} {w : (Σ k, J k) → ℂ} (hw : w ∈ mcPts (mCoordIdeal x)) {s : Ω}
    (hs : RegAt x (mCoordIdeal w) s) : IsValueAt x s w (valAt x s w) := by sorry
