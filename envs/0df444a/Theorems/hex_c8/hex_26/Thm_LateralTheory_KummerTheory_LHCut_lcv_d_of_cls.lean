-- Prove2me | Theorems.hex_c8.hex_26.Thm_LateralTheory_KummerTheory_LHCut_lcv_d_of_cls
-- name    : LateralTheory.KummerTheory.LHCut.lcv_d_of_cls
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:04.06806+00:00
-- url     : https://prove2.me/theorems/c8265e3b-bd14-5ccc-9f11-bcdf7d925514
-- title:
--   LHCut: lcv d of cls
-- statement:
--   The LHCut construction uses the lcv d of cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/EtaleLerayHirschConeSourceComponentVanishesAfter.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/EtaleLerayHirschConeSourceComponentVanishesAfter.lean#L12-L14

import Definitions.hex_9c.hex_e6.Def_Development_EtaleCohomology_KummerTheory_LHCutGlue
import Definitions.hex_5f.hex_88.Def_Development_EtaleCohomology_KummerTheory_EtaleLerayHirschConeSourceComponentVanishesAfter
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut

theorem LateralTheory.KummerTheory.LHCut.lcv_d_of_cls {R : Type} [CommRing R] (hD : Dict) {I : Cx R} {X : Scheme.{0}} {n : ℤ} (n' : ℤ) (h : n + 1 = n')
    x (a : Sec (I.X n) X) (ha : IsCls x a) : Sec.map (I.d n n') a = 0 := by sorry
