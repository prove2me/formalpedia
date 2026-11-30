-- Prove2me | Theorems.hex_48.hex_e0.Thm_HajnalSzemeredi_shift
-- name    : HajnalSzemeredi.shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T22:46:57.072571+00:00
-- url     : https://prove2.me/theorems/48e0e595-38c6-4a81-ba5e-827fa6d0efed
-- title:
--   Hajnal Szemeredi: shift
-- statement:
--   The Hajnal Szemeredi construction uses the shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/hajnal-szemeredi/blob/2a71de73134d10cdfecfe52cec652a386f1aa356/HajnalSzemeredi/Shift.lean#L42-L96
-- source:
--   https://github.com/jtraverso/hajnal-szemeredi/blob/2a71de73134d10cdfecfe52cec652a386f1aa356/HajnalSzemeredi/Shift.lean#L42-L96

module
public import Definitions.hex_7e.hex_65.Def_HajnalSzemeredi_Defs
public import Definitions.hex_68.hex_d7.Def_HajnalSzemeredi_Reach
public import Definitions.hex_c6.hex_17.Def_HajnalSzemeredi_Shift
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Classical Finset Relation
open HajnalSzemeredi
variable {V : Type*} {G : SimpleGraph V}

theorem HajnalSzemeredi.shift {S : Finset V} {P : Finset ℕ} {s lo : ℕ} (K : Finset ℕ) :
    ∀ (c : V → ℕ) (hi : ℕ), IsNear G S P c s lo hi →
      ReflTransGen (fun a b => Mov G S c a b ∧ a ∈ K ∧ b ∈ K) hi lo →
      ∃ c', IsEq G S P c' s := by sorry
