-- Prove2me | Theorems.hex_cc.hex_9d.Thm_LateralTheory_E_TateTwistZeroAugmentationSheaf_aug_nat
-- name    : LateralTheory.E.TateTwistZeroAugmentationSheaf.aug_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:06:14.262296+00:00
-- url     : https://prove2.me/theorems/cc9d5bc6-c16c-557a-8a2d-8185eeaf5136
-- title:
--   Tate Twist Zero Augmentation Sheaf: aug nat
-- statement:
--   The Tate Twist Zero Augmentation Sheaf construction uses the aug nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugHolds.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugHolds.lean#L60-L65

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

theorem LateralTheory.E.TateTwistZeroAugmentationSheaf.aug_nat {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec (tw q 0) U) :
    aug q V (Sec.res g x) = (aug q U x).comap g.base.hom := by sorry
