-- Prove2me | Theorems.hex_6c.hex_fc.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbar_clinear_map_comm
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dbar_clinear_map_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:29:15.254799+00:00
-- url     : https://prove2.me/theorems/6cfcf9c1-21bc-44c6-a84c-a48d278fbdc5
-- title:
--   Flat Acyc: dbar clinear map comm
-- statement:
--   The Flat Acyc construction uses the dbar clinear map comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L150-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L150-L155

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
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
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]

theorem GlobalTheory.TorsionForm.FlatAcyc.dbar_clinear_map_comm {m m' : ℕ} (L : Ext m →L[ℝ] Ext m') (hL : ∀ (c : ℂ) w, L (c • w) = c • L w)
    {F : V → Ext m} {P : V} (hF : DifferentiableAt ℝ F P) (v : V) :
    d01 (fun Q => L (F Q)) P v = L (d01 F P v) := by sorry
