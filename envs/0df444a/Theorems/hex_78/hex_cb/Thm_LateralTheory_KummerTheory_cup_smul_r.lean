-- Prove2me | Theorems.hex_78.hex_cb.Thm_LateralTheory_KummerTheory_cup_smul_r
-- name    : LateralTheory.KummerTheory.cup_smul_r
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:14:00.434718+00:00
-- url     : https://prove2.me/theorems/78cb3054-da9b-5512-a0e8-f59558a49afc
-- title:
--   Kummer Theory: cup smul r
-- statement:
--   The Kummer Theory construction uses the cup smul r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L57-L59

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

theorem LateralTheory.KummerTheory.cup_smul_r (q : ℕ) [NeZero q] {E : Spc} {n m i j : ℤ} (t : ZMod q) (a : Ht q E n i) (y : Ht q E m j) :
    cup q a (t • y) = t • cup q a y := by sorry
