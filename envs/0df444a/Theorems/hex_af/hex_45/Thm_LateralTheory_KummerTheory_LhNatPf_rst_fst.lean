-- Prove2me | Theorems.hex_af.hex_45.Thm_LateralTheory_KummerTheory_LhNatPf_rst_fst
-- name    : LateralTheory.KummerTheory.LhNatPf.rst_fst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:26:15.562915+00:00
-- url     : https://prove2.me/theorems/af4577ac-9d9c-51dd-82c6-3ffa46c576bb
-- title:
--   Lh Nat Pf: rst fst
-- statement:
--   The Lh Nat Pf construction uses the rst fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LhNatPf.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LhNatPf.lean#L12-L14

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_f1.hex_6b.Def_Development_EtaleCohomology_KummerTheory_LhNatPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LhNatPf

theorem LateralTheory.KummerTheory.LhNatPf.rst_fst {X S : Scheme.{0}} (p : X ⟶ S) {V U : Over S} (g : V ⟶ U) :
    LateralTheory.KummerTheory.LHCut.rst p g ≫ pullback.fst p U.hom = pullback.fst p V.hom := by sorry
