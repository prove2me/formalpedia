-- Prove2me | Theorems.hex_d9.hex_f2.Thm_GlobalTheory_HCCommF_gal_id
-- name    : GlobalTheory.HCCommF.gal_id
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:06:11.931426+00:00
-- url     : https://prove2.me/theorems/d9f278b5-fa71-4af7-a9f7-fb0b04bdb3c5
-- title:
--   HCComm F: gal id
-- statement:
--   The HCComm F construction uses the gal id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLComm.lean#L122-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLComm.lean#L122-L123

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBilinCyclic
import Definitions.hex_96.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HCCommF
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]

theorem GlobalTheory.HCCommF.gal_id (n : ℕ) (y : GL (Fin n) F) : gal (RingHom.id F) n y = y := by sorry
