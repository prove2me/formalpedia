-- Prove2me | Theorems.hex_6d.hex_1b.Thm_LateralTheory_KummerTheory_LHCut_lk_aff
-- name    : LateralTheory.KummerTheory.LHCut.lk_aff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:26:50.693786+00:00
-- url     : https://prove2.me/theorems/6d1be673-cea1-5d40-9caf-92babb6bc36a
-- title:
--   LHCut: lk aff
-- statement:
--   The LHCut construction uses the lk aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LocKerPf.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LocKerPf.lean#L8-L13

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_fa.hex_cf.Def_Development_EtaleCohomology_KummerTheory_LocKerPf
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

theorem LateralTheory.KummerTheory.LHCut.lk_aff (X : Scheme.{0}) (x : X) :
    ∃ (B : CommRingCat.{0}) (f : Spec B ⟶ X), IsOpenImmersion f ∧ x ∈ Set.range f := by sorry
