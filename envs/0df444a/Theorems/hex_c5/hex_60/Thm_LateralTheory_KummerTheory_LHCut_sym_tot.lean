-- Prove2me | Theorems.hex_c5.hex_60.Thm_LateralTheory_KummerTheory_LHCut_sym_tot
-- name    : LateralTheory.KummerTheory.LHCut.sym_tot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:28:37.185272+00:00
-- url     : https://prove2.me/theorems/c5604c42-5575-538e-a0d4-213e06a4e830
-- title:
--   LHCut: sym tot
-- statement:
--   The LHCut construction uses the sym tot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeObjPf.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeObjPf.lean#L8-L15

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_KummerTheory_ConeObjPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut

theorem LateralTheory.KummerTheory.LHCut.sym_tot {X S : Scheme.{0}} (p : X ⟶ S) {V U : Over S} (g : V ⟶ U) :
    rst p g ≫ (pullbackSymmetry p U.hom).hom = (pullbackSymmetry p V.hom).hom ≫ (tot p).map g := by sorry
