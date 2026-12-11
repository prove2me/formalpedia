-- Prove2me | Theorems.hex_ac.hex_a4.Thm_GlobalTheory_Poinc_TateSys_unit_eq_one
-- name    : GlobalTheory.Poinc.TateSys.unit_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T17:15:17.985598+00:00
-- url     : https://prove2.me/theorems/aca4955f-b5a0-5e10-89da-7f5b3f6692f3
-- title:
--   Tate Sys: unit eq one
-- statement:
--   The Tate Sys construction uses the unit eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateNontrivial.lean#L126-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateNontrivial.lean#L126-L131

import Mathlib
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrdGeOfForall
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateNontrivial
import Theorems.hex_2a.hex_b4.Thm_GlobalTheory_EndRosati_unit_eq_one
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_GoodPol_unit_eq_one
import Theorems.hex_9f.hex_12.Thm_GlobalTheory_PrimitiveUnitProduct_unit_eq_one
import Theorems.hex_34.hex_a1.Thm_GlobalTheory_UU_BiLift_unit_eq_one
import Theorems.hex_f9.hex_68.Thm_GlobalTheory_UU_UnitRigid_unit_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing GlobalTheory.PolFan GlobalTheory.LocM
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.TateSys.unit_eq_one {e : ℤ ≃ₗ[ℤ] ℤ} : e 1 = 1 ∨ e 1 = -1 := by sorry
