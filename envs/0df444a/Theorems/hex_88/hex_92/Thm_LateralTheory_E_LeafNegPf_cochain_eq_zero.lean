-- Prove2me | Theorems.hex_88.hex_92.Thm_LateralTheory_E_LeafNegPf_cochain_eq_zero
-- name    : LateralTheory.E.LeafNegPf.cochain_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:50.387674+00:00
-- url     : https://prove2.me/theorems/88923bb2-a76b-5512-b66b-c38cd09510cd
-- title:
--   Leaf Neg Pf: cochain eq zero
-- statement:
--   The Leaf Neg Pf construction uses the cochain eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNegPf.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNegPf.lean#L28-L34

import Definitions.hex_6b.hex_42.Def_Development_EtaleCohomology_EtaleSheaves_LeafDegCut
import Definitions.hex_b1.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_LeafNegPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafNegPf

theorem LateralTheory.E.LeafNegPf.cochain_eq_zero (R : Type) [CommRing R] {U E : Spc} (f : U ⟶ E) (F : Shv R) (m : ℤ) (hm : m < 0)
    (z : Cochain (mappingCone ((chains R).map f)) (res R F) m) : z = 0 := by sorry
