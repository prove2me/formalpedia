-- Prove2me | Theorems.hex_78.hex_f8.Thm_LateralTheory_EtaleFoundations_AcycPf_cone_zero
-- name    : LateralTheory.EtaleFoundations.AcycPf.cone_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:26:39.979532+00:00
-- url     : https://prove2.me/theorems/78f890c6-90c3-57b8-8dc0-30f0db0a7c28
-- title:
--   Acyc Pf: cone zero
-- statement:
--   The Acyc Pf construction uses the cone zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L23-L24

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AcycPf

theorem LateralTheory.EtaleFoundations.AcycPf.cone_zero {p N : ℕ} (a : SimplexCategory.mk p ⟶ SimplexCategory.mk N) :
    (cone a).toOrderHom 0 = 0 := by sorry

attribute [defeq] LateralTheory.EtaleFoundations.AcycPf.cone_zero
