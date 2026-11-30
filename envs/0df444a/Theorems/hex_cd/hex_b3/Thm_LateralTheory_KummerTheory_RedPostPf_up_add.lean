-- Prove2me | Theorems.hex_cd.hex_b3.Thm_LateralTheory_KummerTheory_RedPostPf_up_add
-- name    : LateralTheory.KummerTheory.RedPostPf.up_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:34:41.919274+00:00
-- url     : https://prove2.me/theorems/cdb33157-c6cd-5b1a-b8b5-659aaa153300
-- title:
--   Red Post Pf: up add
-- statement:
--   The Red Post Pf construction uses the up add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedPostPf.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedPostPf.lean#L53-L54

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_65.hex_9b.Def_Development_EtaleCohomology_KummerTheory_RedPostPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedPostPf
open LateralTheory.KummerTheory.BockCut
variable {S R : Type} [CommRing S] [CommRing R]

theorem LateralTheory.KummerTheory.RedPostPf.up_add {F : Shv S} (φ : R →+* S) {U : Scheme.{0}} (a b : Sec ((restr φ).obj F) U) :
    up φ (a + b) = up φ a + up φ b := by sorry
