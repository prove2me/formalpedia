-- Prove2me | Theorems.hex_9f.hex_c6.Thm_LateralTheory_E_LeafActSheafPf_etaleTwistZero_augmentation_map_add
-- name    : LateralTheory.E.LeafActSheafPf.etaleTwistZero_augmentation_map_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:08:50.116166+00:00
-- url     : https://prove2.me/theorems/9fc6fe1f-f9ca-551f-b674-742e49e13e0b
-- title:
--   Leaf Act Sheaf Pf: etale Twist Zero augmentation map add
-- statement:
--   The Leaf Act Sheaf Pf construction uses the etale Twist Zero augmentation map add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L82-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L82-L83

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafActSheafPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitActPfAug LateralTheory.E.LeafUnitPairPf LateralTheory.E.LeafUnitActPf
variable {q : ℕ}

theorem LateralTheory.E.LeafActSheafPf.etaleTwistZero_augmentation_map_add {V : Scheme.{0}} (x y : (twF q 0).obj Γ(V, ⊤)) :
    aug q Γ(V, ⊤) (x + y) = aug q Γ(V, ⊤) x + aug q Γ(V, ⊤) y := by sorry
