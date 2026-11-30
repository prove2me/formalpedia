-- Prove2me | Theorems.hex_87.hex_6d.Thm_LateralTheory_KummerTheory_ext_zero
-- name    : LateralTheory.KummerTheory.ext_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:14:00.38349+00:00
-- url     : https://prove2.me/theorems/876def49-24fd-593d-823f-61c52e4ec1f1
-- title:
--   Kummer Theory: ext zero
-- statement:
--   The Kummer Theory construction uses the ext zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L81-L83

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_ea.hex_bf.Def_Development_EtaleCohomology_KummerTheory_StalkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.ext_zero (q : ℕ) [NeZero q] {X Y S : Scheme.{0}} (pX : X ⟶ S) (pY : Y ⟶ S) (a n i : ℤ) (x : Ht q (sch.obj X) a i) :
    ext q pX pY a n i x 0 = 0 := by sorry
