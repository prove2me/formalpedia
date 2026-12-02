-- Prove2me | Theorems.hex_58.hex_d4.Thm_LateralTheory_KummerTheory_HomKillPf_nat_sec
-- name    : LateralTheory.KummerTheory.HomKillPf.nat_sec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:14:23.064846+00:00
-- url     : https://prove2.me/theorems/58d4b094-9654-5835-831e-0ab009785baf
-- title:
--   Hom Kill Pf: nat sec
-- statement:
--   The Hom Kill Pf construction uses the nat sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/HomKillPf.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/HomKillPf.lean#L42-L45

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

theorem LateralTheory.KummerTheory.HomKillPf.nat_sec {F G : SlShv Λ S} (f : F ⟶ G) {U V : Over S} (g : V ⟶ U) (x : F.obj.obj (op U)) :
    (f.hom.app (op V)).hom ((F.obj.map g.op).hom x) = (G.obj.map g.op).hom ((f.hom.app (op U)).hom x) := by sorry
