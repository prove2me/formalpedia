-- Prove2me | Theorems.hex_a4.hex_52.Thm_GlobalTheory_PDivGroup_finrank_omega_eq_of_iso
-- name    : GlobalTheory.PDivGroup.finrank_omega_eq_of_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:05:34.481484+00:00
-- url     : https://prove2.me/theorems/a452b4c8-73d6-5883-953e-0c2c0f959fae
-- title:
--   PDiv Group: finrank omega eq of iso
-- statement:
--   The PDiv Group construction uses the finrank omega eq of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneModulesFreeFinite.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneModulesFreeFinite.lean#L42-L46

import Mathlib
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory
open GlobalTheory.PDivGroup
variable {p : ℕ} {R : Type} [CommRing R]
variable [Fact p.Prime]

theorem GlobalTheory.PDivGroup.finrank_omega_eq_of_iso {G H : PDivGroup p R} (e : G ≅ H) :
    Module.finrank R H.omega = Module.finrank R G.omega := by sorry
