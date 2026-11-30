-- Prove2me | Theorems.hex_cd.hex_06.Thm_SoficGroups_KunActualSoficRootRadius_mem_generator_pow_of_chosen_word_length
-- name    : SoficGroups.KunActualSoficRootRadius.mem_generator_pow_of_chosen_word_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:26.206993+00:00
-- url     : https://prove2.me/theorems/cd064b95-8a91-46ef-909d-a307a089e8af
-- title:
--   SoficGroups.KunActualSoficRootRadius.mem_generator_pow_of_chosen_word_length
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunActualSoficRootRadius
open Filter Topology
open scoped BigOperators Pointwise

theorem SoficGroups.KunActualSoficRootRadius.mem_generator_pow_of_chosen_word_length
    {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (hone : 1 ∈ S)
    (w : G → List ↥S)
    (hw : ∀ g, ((w g).map fun i : ↥S => (i : G)).prod = g)
    {g : G} {r : ℕ} (hgr : (w g).length ≤ r) :
    g ∈ S ^ r := by sorry
