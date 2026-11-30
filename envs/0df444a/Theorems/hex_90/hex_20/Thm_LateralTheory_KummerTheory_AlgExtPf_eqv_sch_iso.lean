-- Prove2me | Theorems.hex_90.hex_20.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_sch_iso
-- name    : LateralTheory.KummerTheory.AlgExtPf.eqv_sch_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:21:54.17496+00:00
-- url     : https://prove2.me/theorems/9020e7bc-012a-576f-956f-11ee201ac57d
-- title:
--   Alg Ext Pf: eqv sch iso
-- statement:
--   The Alg Ext Pf construction uses the eqv sch iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AlgExtPf.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AlgExtPf.lean#L27-L27

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_43.hex_b1.Def_Development_EtaleCohomology_KummerTheory_AlgExtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AlgExtPf
variable {R : Type} [CommRing R] (F : Shv R)

theorem LateralTheory.KummerTheory.AlgExtPf.eqv_sch_iso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] : Eqv R (sch.map f) F := by sorry
