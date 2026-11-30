-- Prove2me | Theorems.hex_55.hex_ad.Thm_LateralTheory_E_TateTwistZeroAugmentationSheaf_aug_gen
-- name    : LateralTheory.E.TateTwistZeroAugmentationSheaf.aug_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:06:01.803139+00:00
-- url     : https://prove2.me/theorems/55adb0f2-6f39-581c-b216-72dd10516677
-- title:
--   Tate Twist Zero Augmentation Sheaf: aug gen
-- statement:
--   The Tate Twist Zero Augmentation Sheaf construction uses the aug gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugHolds.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugHolds.lean#L67-L76

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_5b.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_AugHolds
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

theorem LateralTheory.E.TateTwistZeroAugmentationSheaf.aug_gen (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)) : aug q U (twGen 0 ζ) = 1 := by sorry
