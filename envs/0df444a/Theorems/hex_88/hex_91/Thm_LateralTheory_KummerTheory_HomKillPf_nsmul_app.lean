-- Prove2me | Theorems.hex_88.hex_91.Thm_LateralTheory_KummerTheory_HomKillPf_nsmul_app
-- name    : LateralTheory.KummerTheory.HomKillPf.nsmul_app
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:14:24.805461+00:00
-- url     : https://prove2.me/theorems/8891c80b-e024-5b2b-874a-248e0b2e58ba
-- title:
--   Hom Kill Pf: nsmul app
-- statement:
--   The Hom Kill Pf construction uses the nsmul app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/HomKillPf.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/HomKillPf.lean#L32-L37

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

theorem LateralTheory.KummerTheory.HomKillPf.nsmul_app {F G : SlShv Λ S} (f : F ⟶ G) (N : ℕ)
    (U : Over S) (x : F.obj.obj (op U)) :
    ((N • f).hom.app (op U)).hom x = N • (f.hom.app (op U)).hom x := by sorry
