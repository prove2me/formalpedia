-- Prove2me | Theorems.hex_4d.hex_76.Thm_LateralTheory_KummerTheory_HomKillPf_hom_eq_zero
-- name    : LateralTheory.KummerTheory.HomKillPf.hom_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:14:24.799623+00:00
-- url     : https://prove2.me/theorems/4d768ad0-a868-56f4-a5c8-5048f40e41b6
-- title:
--   Hom Kill Pf: hom eq zero
-- statement:
--   The Hom Kill Pf construction uses the hom eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/HomKillPf.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/HomKillPf.lean#L47-L51

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_40.hex_0d.Def_Development_EtaleCohomology_KummerTheory_HomKillPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.HomKillPf
open LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ] {S : Scheme.{0}}

theorem LateralTheory.KummerTheory.HomKillPf.hom_eq_zero {F G : SlShv Λ S} (f : F ⟶ G)
    (h : ∀ (U : Over S) (x : F.obj.obj (op U)), (f.hom.app (op U)).hom x = 0) : f = 0 := by sorry
