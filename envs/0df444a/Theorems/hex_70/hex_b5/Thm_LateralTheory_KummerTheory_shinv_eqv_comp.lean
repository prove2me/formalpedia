-- Prove2me | Theorems.hex_70.hex_b5.Thm_LateralTheory_KummerTheory_shinv_eqv_comp
-- name    : LateralTheory.KummerTheory.shinv_eqv_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:21:49.028588+00:00
-- url     : https://prove2.me/theorems/70b5601b-c0c2-50b4-96bf-7c50efae4a56
-- title:
--   Kummer Theory: shinv eqv comp
-- statement:
--   The Kummer Theory construction uses the shinv eqv comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInvPf.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInvPf.lean#L18-L20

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

theorem LateralTheory.KummerTheory.shinv_eqv_comp {R : Type} [CommRing R] {E E' E'' : Spc} {f : E ⟶ E'} {g : E' ⟶ E''} {F : Shv R}
    (hf : Eqv R f F) (hg : Eqv R g F) : Eqv R (f ≫ g) F := by sorry
