-- Prove2me | Theorems.hex_7e.hex_10.Thm_LateralTheory_E_GlueRelPfCone_pre_pull_zero
-- name    : LateralTheory.E.GlueRelPfCone.pre_pull_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:43.683185+00:00
-- url     : https://prove2.me/theorems/7e109ce1-e7a9-5d04-9f01-b98e3c1d0e15
-- title:
--   Glue Rel Pf Cone: pre pull zero
-- statement:
--   The Glue Rel Pf Cone construction uses the pre pull zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlueRelPfCone.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlueRelPfCone.lean#L8-L17

import Definitions.hex_ae.hex_41.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPf
import Definitions.hex_78.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPfCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC CochainComplex.HomComplex CochainComplex
open LateralTheory LateralTheory.E LateralTheory.E.GlueRelPfCone

theorem LateralTheory.E.GlueRelPfCone.pre_pull_zero (R : Type) [CommRing R] {K L : Cx R} (φ : K ⟶ L) (F : Shv R) (m : ℤ) (b : HK R L F m) :
    HK.pre R (mappingCone.fst φ) F m (m + 1) (add_comm 1 m) (HK.pull R φ F m b) = 0 := by sorry
