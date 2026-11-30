-- Prove2me | Theorems.hex_a0.hex_b2.Thm_LateralTheory_DivDb_TorusPtPf_coeff_E
-- name    : LateralTheory.DivDb.TorusPtPf.coeff_E
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:28.364674+00:00
-- url     : https://prove2.me/theorems/a0b214fb-1f60-5152-b781-bb21fceaa300
-- title:
--   Torus Pt Pf: coeff E
-- statement:
--   The Torus Pt Pf construction uses the coeff E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TorusPtPf.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TorusPtPf.lean#L11-L12

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_19.hex_46.Def_Development_EtaleCohomology_DivisorCycles_TorusPtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TorusPtPf
open LateralTheory.DivDb
variable {C : Type} [Field C] [CharZero C]

theorem LateralTheory.DivDb.TorusPtPf.coeff_E (a : C) (k : ℕ) : PowerSeries.coeff k (E a) = a ^ k * (k.factorial : C)⁻¹ := by sorry
