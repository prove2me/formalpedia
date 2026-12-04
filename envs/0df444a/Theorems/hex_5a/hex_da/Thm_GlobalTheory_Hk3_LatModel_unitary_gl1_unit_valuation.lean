-- Prove2me | Theorems.hex_5a.hex_da.Thm_GlobalTheory_Hk3_LatModel_unitary_gl1_unit_valuation
-- name    : GlobalTheory.Hk3.LatModel.unitary_gl1_unit_valuation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:04:59.869468+00:00
-- url     : https://prove2.me/theorems/5ada0a35-dc6c-5cf4-ac11-0b81ce6f9951
-- title:
--   Lat Model: unitary gl1 unit valuation
-- statement:
--   The Lat Model construction uses the unitary gl1 unit valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryGl1UnitValuation.lean#L208-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryGl1UnitValuation.lean#L208-L220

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

theorem GlobalTheory.Hk3.LatModel.unitary_gl1_unit_valuation {σ : L →+* L} (hv : ∀ x, Valued.v (σ x) = Valued.v x)
    (g : Formalism.UG.UJ σ ((1 : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L)) :
    σ ((g : GL (Fin 1) L) 0 0) * (g : GL (Fin 1) L) 0 0 = 1 ∧ Valued.v ((g : GL (Fin 1) L) 0 0) = 1 := by sorry
