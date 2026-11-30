-- Prove2me | Theorems.hex_b4.hex_6d.Thm_GlobalTheory_TorsionForm_isAddFundamentalDomain_preimage_latAct
-- name    : GlobalTheory.TorsionForm.isAddFundamentalDomain_preimage_latAct
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:47:38.726468+00:00
-- url     : https://prove2.me/theorems/b46d465f-5139-4b5f-82c5-06e22474f611
-- title:
--   Torsion Form: is Add Fundamental Domain preimage lat Act
-- statement:
--   The Torsion Form construction uses the is Add Fundamental Domain preimage lat Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSymplecticPreimage.lean#L36-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSymplecticPreimage.lean#L36-L58

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_b5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSymplecticPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm

theorem GlobalTheory.TorsionForm.isAddFundamentalDomain_preimage_latAct {g : ℕ} (M : Submodule ℤ (Fl g)) (γ : Sp g)
    (D : Set (Fl g)) (hD : IsAddFundamentalDomain (latAct M γ) D volume) :
    IsAddFundamentalDomain M ((fun x : Fl g => x ᵥ* (γ⁻¹).mat) ⁻¹' D) volume := by sorry
