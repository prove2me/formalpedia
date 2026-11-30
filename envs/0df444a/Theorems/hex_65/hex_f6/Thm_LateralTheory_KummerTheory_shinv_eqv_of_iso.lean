-- Prove2me | Theorems.hex_65.hex_f6.Thm_LateralTheory_KummerTheory_shinv_eqv_of_iso
-- name    : LateralTheory.KummerTheory.shinv_eqv_of_iso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:21:48.895944+00:00
-- url     : https://prove2.me/theorems/65f69037-3604-526a-ae2c-aa347e824ad2
-- title:
--   Kummer Theory: shinv eqv of iso
-- statement:
--   The Kummer Theory construction uses the shinv eqv of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInvPf.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInvPf.lean#L8-L12

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_e0.hex_e1.Def_Development_EtaleCohomology_KummerTheory_SHInvPf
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
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.shinv_eqv_of_iso {R : Type} [CommRing R] {E E' : Spc} (f : E ⟶ E') [IsIso f] (F : Shv R) : Eqv R f F := by sorry
