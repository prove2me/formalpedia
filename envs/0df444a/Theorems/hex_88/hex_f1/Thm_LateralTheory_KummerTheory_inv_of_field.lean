-- Prove2me | Theorems.hex_88.hex_f1.Thm_LateralTheory_KummerTheory_inv_of_field
-- name    : LateralTheory.KummerTheory.inv_of_field
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:22:47.953524+00:00
-- url     : https://prove2.me/theorems/88f196c0-af96-5698-8693-de77bf56f6c4
-- title:
--   Kummer Theory: inv of field
-- statement:
--   The Kummer Theory construction uses the inv of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/InvOfField.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/InvOfField.lean#L15-L19

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_7a.hex_27.Def_Development_EtaleCohomology_KummerTheory_InvOfField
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

theorem LateralTheory.KummerTheory.inv_of_field (l : ℕ) (k : Type) [Field k] (hl : IsUnit (l : k)) {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) : Inv l (sch.obj X) := by sorry
