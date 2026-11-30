-- Prove2me | Theorems.hex_81.hex_8c.Thm_LateralTheory_E_TateTwistZeroAugmentationBijective_Tw0_of
-- name    : LateralTheory.E.TateTwistZeroAugmentationBijective.Tw0_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:02:44.148152+00:00
-- url     : https://prove2.me/theorems/818cab8c-b510-50e2-88e1-8a68c25a259c
-- title:
--   Tate Twist Zero Augmentation Bijective: Tw0 of
-- statement:
--   The Tate Twist Zero Augmentation Bijective construction uses the Tw0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBij.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBij.lean#L17-L27

import Definitions.hex_a0.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LCIsoPf
import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.TateTwistZeroAugmentationBijective

theorem LateralTheory.E.TateTwistZeroAugmentationBijective.Tw0_of (hA : Aug) (hB : AugBij) : LateralTheory.E.LCIsoPf.Tw0 := by sorry
