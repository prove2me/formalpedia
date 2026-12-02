-- Prove2me | Theorems.hex_84.hex_f4.Thm_SheetDecomposition_ballMeas_star
-- name    : SheetDecomposition.ballMeas_star
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:23:23.464568+00:00
-- url     : https://prove2.me/theorems/84f4c182-e74d-5a81-b3d4-80d71517b156
-- title:
--   Sheet Decomposition: ball Meas star
-- statement:
--   The Sheet Decomposition construction uses the ball Meas star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolRed.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolRed.lean#L32-L39

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_a8.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugateUniversalFamily
import Definitions.hex_37.hex_80.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolRed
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
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
  GlobalTheory.CompanionTheory.Ar.Cusp.ConjFam
open scoped ComplexOrder
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ} (q : Ψ × Fin j × Fin j' ≃ Fin n)

theorem SheetDecomposition.ballMeas_star {S : Set (Fin n → ℂ)} (hS : MeasurableSet S) (hD : S ⊆ ballDom q) :
    ballMeas q (star ⁻¹' S) = ballMeas q S := by sorry
