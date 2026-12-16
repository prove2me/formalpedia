-- Prove2me | Theorems.hex_b9.hex_76.Thm_GlobalTheory_T_exists_coeffwise_derivation_mvPowerSeries
-- name    : GlobalTheory.T.exists_coeffwise_derivation_mvPowerSeries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:03:26.99926+00:00
-- url     : https://prove2.me/theorems/b9766058-4662-5193-bcf8-b73ec7384614
-- title:
--   T: exists coeffwise derivation mv Power Series
-- statement:
--   The T construction uses the exists coeffwise derivation mv Power Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoeffwiseDerivationMvPowerSeriesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoeffwiseDerivationMvPowerSeriesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_81.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffwiseDerivationMvPowerSeries
import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
import Definitions.hex_56.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffwiseDerivationMvPowerSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_coeffwise_derivation_mvPowerSeries : ∀ (σ R : Type) [CommRing R] (D : Derivation ℤ R R), ∃ E : Derivation ℤ (MvPowerSeries σ R) (MvPowerSeries σ R), ∀ F α, MvPowerSeries.coeff α (E F) = D (MvPowerSeries.coeff α F) := by sorry
