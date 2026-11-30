-- Prove2me | Theorems.hex_b5.hex_ec.Thm_LateralTheory_E_LeafShMapZeroPf_Glue_LeafShMapZero_of
-- name    : LateralTheory.E.LeafShMapZeroPf.Glue.LeafShMapZero_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:08:44.21914+00:00
-- url     : https://prove2.me/theorems/b5ecae5e-87b0-519b-ad4d-a44fff101698
-- title:
--   Glue: Leaf Sh Map Zero of
-- statement:
--   The Glue construction uses the Leaf Sh Map Zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZeroSheafMaps/LeafShMapZeroOf.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZeroSheafMaps/LeafShMapZeroOf.lean#L6-L7

import Definitions.hex_ec.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps_EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerat
import Definitions.hex_27.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps_LeafShMapZeroOf
import Theorems.hex_05.hex_f5.Thm_LateralTheory_E_LeafShMapZeroPf_LeafShMapZero_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.LeafShMapZeroPf LateralTheory.E.LeafShMapZeroPf.Glue
open LateralTheory.E.LeafDegCut LateralTheory.E.LeafShMapZeroPf LateralTheory.E.LeafShMapZeroPf.Gen

theorem LateralTheory.E.LeafShMapZeroPf.Glue.LeafShMapZero_of (hA : EtaleLift') (hG : EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerators) : LeafShMapZero := by sorry
