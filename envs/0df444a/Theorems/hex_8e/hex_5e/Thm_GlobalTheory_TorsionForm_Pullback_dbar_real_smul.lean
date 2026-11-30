-- Prove2me | Theorems.hex_8e.hex_5e.Thm_GlobalTheory_TorsionForm_Pullback_dbar_real_smul
-- name    : GlobalTheory.TorsionForm.Pullback.dbar_real_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:41:36.005187+00:00
-- url     : https://prove2.me/theorems/8e5e3b81-4588-42a4-b1c9-440ccaa219a8
-- title:
--   Pullback: dbar real smul
-- statement:
--   The Pullback construction uses the dbar real smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L93-L95

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {m : ℕ}

theorem GlobalTheory.TorsionForm.Pullback.dbar_real_smul (f : Pt E g → Ext m) (P v : Pt E g) (r : ℝ) :
    d01 f P (r • v) = r • d01 f P v := by sorry
