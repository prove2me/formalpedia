-- Prove2me | Theorems.hex_97.hex_15.Thm_P2M_GlobalTheory_Amitsur_eval__charpolyRev_ea2641f0dd01
-- name    : P2M_GlobalTheory_Amitsur_eval__charpolyRev_ea2641f0dd01
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:24:25.432659+00:00
-- url     : https://prove2.me/theorems/9715845d-2ba5-4dfb-a5db-f057357dbc11
-- title:
--   P2 M Global Theory Amitsur eval  charpoly Rev ea2641f0dd01: P2 M Global Theory Amitsur eval  charpoly Rev ea2641f0dd01
-- statement:
--   The P2 M Global Theory Amitsur eval  charpoly Rev ea2641f0dd01 construction uses the P2 M Global Theory Amitsur eval  charpoly Rev ea2641f0dd01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDetGenericSumMemOfCharpolyCoeffMem.lean#L95-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDetGenericSumMemOfCharpolyCoeffMem.lean#L95-L101

import Mathlib
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetGenericSumMemOfCharpolyCoeffMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory
open GlobalTheory.Amitsur
open Matrix Polynomial

theorem P2M_GlobalTheory_Amitsur_eval__charpolyRev_ea2641f0dd01 {R A ι : Type*} [CommRing R] [CommRing A] [Fintype ι] [DecidableEq ι]
    (φ : R →+* A) (u : A) (s : Matrix ι ι R) :
    (1 - u • s.map φ).det = s.charpolyRev.eval₂ φ u := by sorry

alias «GlobalTheory».«Amitsur».«eval₂_charpolyRev» := P2M_GlobalTheory_Amitsur_eval__charpolyRev_ea2641f0dd01
