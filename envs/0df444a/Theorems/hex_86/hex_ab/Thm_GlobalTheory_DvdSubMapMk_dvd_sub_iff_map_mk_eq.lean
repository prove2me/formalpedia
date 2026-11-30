-- Prove2me | Theorems.hex_86.hex_ab.Thm_GlobalTheory_DvdSubMapMk_dvd_sub_iff_map_mk_eq
-- name    : GlobalTheory.DvdSubMapMk.dvd_sub_iff_map_mk_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:55:15.281908+00:00
-- url     : https://prove2.me/theorems/86abd38b-e6b4-5a15-aa36-31de11b411b3
-- title:
--   Dvd Sub Map Mk: dvd sub iff map mk eq
-- statement:
--   The Dvd Sub Map Mk construction uses the dvd sub iff map mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvdSubIffMapMkEq.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvdSubIffMapMkEq.lean#L7-L15

import Mathlib
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubIffMapMkEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1 u_2 u_3
open GlobalTheory GlobalTheory.DvdSubMapMk

theorem GlobalTheory.DvdSubMapMk.dvd_sub_iff_map_mk_eq {R : Type u_1} [inst : CommRing R] {p : Type u_2} {q : Type u_3}
    (a : R) (A B : Matrix p q R) :
    (∀ (i : p) (j : q), a ∣ (A - B) i j) ↔
      Matrix.map A (⇑(Ideal.Quotient.mk (Ideal.span {a})) : R → R ⧸ Ideal.span {a}) =
        Matrix.map B (⇑(Ideal.Quotient.mk (Ideal.span {a})) : R → R ⧸ Ideal.span {a}) := by sorry
