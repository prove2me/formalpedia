-- Prove2me | Theorems.hex_5d.hex_ba.Thm_GlobalTheory_mvPowerSeries_derivation_coeffwise
-- name    : GlobalTheory.mvPowerSeries_derivation_coeffwise
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:35:13.656883+00:00
-- url     : https://prove2.me/theorems/5dba00ff-b5f4-5a2e-9b99-b1f0d26d3ec6
-- title:
--   Global Theory: mv Power Series derivation coeffwise
-- statement:
--   The Global Theory construction uses the mv Power Series derivation coeffwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoeffwiseDerivationMvPowerSeries.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoeffwiseDerivationMvPowerSeries.lean#L8-L37

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
import Definitions.hex_81.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffwiseDerivationMvPowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
open GlobalTheory

theorem GlobalTheory.mvPowerSeries_derivation_coeffwise (σ R : Type) [CommRing R] (D : Derivation ℤ R R) :
    ∃ E : Derivation ℤ (MvPowerSeries σ R) (MvPowerSeries σ R),
      ∀ F α, MvPowerSeries.coeff α (E F) = D (MvPowerSeries.coeff α F) := by sorry
