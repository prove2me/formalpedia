-- Prove2me | Theorems.hex_81.hex_af.Thm_LateralTheory_KummerTheory_AffRingPf_AffRing_of
-- name    : LateralTheory.KummerTheory.AffRingPf.AffRing_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:27:23.362178+00:00
-- url     : https://prove2.me/theorems/81affd2a-8fb3-5d09-9fc9-951d4021d7c3
-- title:
--   Aff Ring Pf: Aff Ring of
-- statement:
--   The Aff Ring Pf construction uses the Aff Ring of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AffRingPf.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AffRingPf.lean#L48-L60

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_61.hex_1b.Def_Development_EtaleCohomology_KummerTheory_AffRingPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AffRingPf
variable {X : Scheme.{0}} [IsAffine X] {R : CommRingCat.{0}} (p : X ⟶ Spec R)

theorem LateralTheory.KummerTheory.AffRingPf.AffRing_of : LateralTheory.KummerTheory.ContCut.AffRing := by sorry
