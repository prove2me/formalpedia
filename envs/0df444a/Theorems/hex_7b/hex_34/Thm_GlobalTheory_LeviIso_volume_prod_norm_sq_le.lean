-- Prove2me | Theorems.hex_7b.hex_34.Thm_GlobalTheory_LeviIso_volume_prod_norm_sq_le
-- name    : GlobalTheory.LeviIso.volume_prod_norm_sq_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:34:22.654337+00:00
-- url     : https://prove2.me/theorems/7b34867d-e877-521d-9e1e-0c0e0f64ad09
-- title:
--   Levi Iso: volume prod norm sq le
-- statement:
--   The Levi Iso construction uses the volume prod norm sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasEuclideanBallVolumeSublevelAsymptoticsProd.lean#L65-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasEuclideanBallVolumeSublevelAsymptoticsProd.lean#L65-L77

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_27.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeSublevelAsymptoticsProd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.LeviIso

theorem GlobalTheory.LeviIso.volume_prod_norm_sq_le (d e : ℕ) (t : ℝ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin e)))) {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ t}
      = volume {u : EuclideanSpace ℝ (Fin (d + e)) | ‖u‖ ^ 2 ≤ t} := by sorry
