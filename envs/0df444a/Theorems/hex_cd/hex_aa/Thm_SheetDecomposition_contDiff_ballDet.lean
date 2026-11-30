-- Prove2me | Theorems.hex_cd.hex_aa.Thm_SheetDecomposition_contDiff_ballDet
-- name    : SheetDecomposition.contDiff_ballDet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:12:01.874101+00:00
-- url     : https://prove2.me/theorems/cdaa6f69-d9ac-548c-9dd9-de9baca8fe07
-- title:
--   Sheet Decomposition: cont Diff ball Det
-- statement:
--   The Sheet Decomposition construction uses the cont Diff ball Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ContDiffAtBallPot.lean#L129-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ContDiffAtBallPot.lean#L129-L147

import Mathlib
import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_87.hex_dc.Def_Development_WeilBound_CoreStatements_VolumeEquality_ContDiffAtBallPot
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
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ENNReal ComplexOrder
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}

theorem SheetDecomposition.contDiff_ballDet (q : Ψ × Fin j × Fin j' ≃ Fin n) (τ : Ψ) :
    ContDiff ℝ 2 fun t => (1 - (ballMat q t τ)ᴴ * ballMat q t τ).det := by sorry
