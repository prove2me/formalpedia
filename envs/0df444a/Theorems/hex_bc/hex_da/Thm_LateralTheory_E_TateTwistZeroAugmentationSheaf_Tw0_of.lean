-- Prove2me | Theorems.hex_bc.hex_da.Thm_LateralTheory_E_TateTwistZeroAugmentationSheaf_Tw0_of
-- name    : LateralTheory.E.TateTwistZeroAugmentationSheaf.Tw0_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:09:26.004128+00:00
-- url     : https://prove2.me/theorems/bcdafa9b-5432-5d87-ace5-ae6c50192d6a
-- title:
--   Tate Twist Zero Augmentation Sheaf: Tw0 of
-- statement:
--   The Tate Twist Zero Augmentation Sheaf construction uses the Tw0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugHolds.lean#L80-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugHolds.lean#L80-L80

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_5b.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_AugHolds
import Theorems.hex_81.hex_8c.Thm_LateralTheory_E_TateTwistZeroAugmentationBijective_Tw0_of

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
open LateralTheory LateralTheory.E LateralTheory.E.TateTwistZeroAugmentationSheaf
variable (q : ℕ)

theorem LateralTheory.E.TateTwistZeroAugmentationSheaf.Tw0_of (hB : LateralTheory.E.TateTwistZeroAugmentationBijective.AugBij) : LateralTheory.E.LCIsoPf.Tw0 := by sorry
