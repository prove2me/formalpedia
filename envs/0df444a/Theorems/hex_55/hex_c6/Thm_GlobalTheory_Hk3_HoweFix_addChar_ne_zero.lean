-- Prove2me | Theorems.hex_55.hex_c6.Thm_GlobalTheory_Hk3_HoweFix_addChar_ne_zero
-- name    : GlobalTheory.Hk3.HoweFix.addChar_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:30:01.877314+00:00
-- url     : https://prove2.me/theorems/55c6ed1e-b105-5f9c-9883-87f0f78e2a15
-- title:
--   Howe Fix: add Char ne zero
-- statement:
--   The Howe Fix construction uses the add Char ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeisenbergTranslateFixedIntegralUnitary.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeisenbergTranslateFixedIntegralUnitary.lean#L57-L61

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_95.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependentStatement
import Definitions.hex_0f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeisenbergTranslateFixedIntegralUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweFix
open Formalism.UG GlobalTheory.Hk3.HoweDuality
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.HoweFix.addChar_ne_zero (ψ : AddChar L ℂ) (a : L) : ψ a ≠ 0 := by sorry
