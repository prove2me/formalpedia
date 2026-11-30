-- Prove2me | Theorems.hex_75.hex_3c.Thm_LateralTheory_E_LeafShMapZeroPf_Gen_LeafGen_of
-- name    : LateralTheory.E.LeafShMapZeroPf.Gen.LeafGen_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:57:54.790074+00:00
-- url     : https://prove2.me/theorems/753cfbb8-387d-5f0d-b28a-30852e025716
-- title:
--   Gen: Leaf Gen of
-- statement:
--   The Gen construction uses the Leaf Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZeroSheafMaps/EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerat.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZeroSheafMaps/EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerat.lean#L19-L27

import Definitions.hex_67.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps
import Definitions.hex_ec.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps_EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafShMapZeroPf LateralTheory.E.LeafShMapZeroPf.Gen
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafShMapZeroPf

theorem LateralTheory.E.LeafShMapZeroPf.Gen.LeafGen_of (hG : EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerators) : LeafGen := by sorry
