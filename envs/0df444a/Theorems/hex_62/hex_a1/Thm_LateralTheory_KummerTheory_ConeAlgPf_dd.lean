-- Prove2me | Theorems.hex_62.hex_a1.Thm_LateralTheory_KummerTheory_ConeAlgPf_dd
-- name    : LateralTheory.KummerTheory.ConeAlgPf.dd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:27:00.262303+00:00
-- url     : https://prove2.me/theorems/62a189fa-a63a-5c83-99ea-728cf9dda95f
-- title:
--   Cone Alg Pf: dd
-- statement:
--   The Cone Alg Pf construction uses the dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L24-L26

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_a3.hex_52.Def_Development_EtaleCohomology_KummerTheory_ConeAlgPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ConeAlgPf
open LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ]

theorem LateralTheory.KummerTheory.ConeAlgPf.dd {C : Cx Λ} (i j k : ℤ) {U : Scheme.{0}} (a : Sec (C.X i) U) :
    Sec.map (C.d j k) (Sec.map (C.d i j) a) = 0 := by sorry
