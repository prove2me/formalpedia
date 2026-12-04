-- Prove2me | Theorems.hex_6e.hex_e5.Thm_GlobalTheory_Hk3_LatModel_exists_psi
-- name    : GlobalTheory.Hk3.LatModel.exists_psi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:04:38.729434+00:00
-- url     : https://prove2.me/theorems/6ee5538b-1138-5d5f-a8a3-5c0ea15a6599
-- title:
--   Lat Model: exists psi
-- statement:
--   The Lat Model construction uses the exists psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryGl1UnitValuation.lean#L165-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryGl1UnitValuation.lean#L165-L183

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_18.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGl1UnitValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.LatModel
open Classical
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.LatModel.exists_psi (ϖ : L) (hϖ : ϖ⁻¹ ∉ Formalism.UG.intL L) :
    ∃ ψ : AddChar L ℂ, (∀ a ∈ Formalism.UG.intL L, ψ a = 1) ∧ ψ ϖ⁻¹ ≠ 1 := by sorry
