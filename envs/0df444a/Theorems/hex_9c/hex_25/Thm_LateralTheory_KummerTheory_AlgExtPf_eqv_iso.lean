-- Prove2me | Theorems.hex_9c.hex_25.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_iso
-- name    : LateralTheory.KummerTheory.AlgExtPf.eqv_iso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:22:00.279716+00:00
-- url     : https://prove2.me/theorems/9c252c11-7d59-5514-89c1-0e7f8fb0d87a
-- title:
--   Alg Ext Pf: eqv iso
-- statement:
--   The Alg Ext Pf construction uses the eqv iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AlgExtPf.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AlgExtPf.lean#L22-L25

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

theorem LateralTheory.KummerTheory.AlgExtPf.eqv_iso {E E' : Spc} (f : E ⟶ E') [IsIso f] : Eqv R f F := by sorry
