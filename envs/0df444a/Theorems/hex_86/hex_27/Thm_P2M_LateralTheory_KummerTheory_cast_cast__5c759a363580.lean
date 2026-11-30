-- Prove2me | Theorems.hex_86.hex_27.Thm_P2M_LateralTheory_KummerTheory_cast_cast__5c759a363580
-- name    : P2M_LateralTheory_KummerTheory_cast_cast__5c759a363580
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:14:00.228254+00:00
-- url     : https://prove2.me/theorems/86274ed7-6ec3-586e-bb00-009f0e0706bb
-- title:
--   P2 M Lateral Theory Kummer Theory cast cast  5c759a363580: P2 M Lateral Theory Kummer Theory cast cast  5c759a363580
-- statement:
--   The P2 M Lateral Theory Kummer Theory cast cast  5c759a363580 construction uses the P2 M Lateral Theory Kummer Theory cast cast  5c759a363580 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L41-L43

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

theorem P2M_LateralTheory_KummerTheory_cast_cast__5c759a363580 (q : ℕ) {E : Spc} {n i n' i' n'' i'' : ℤ} (h1 : n = n') (h2 : i = i') (h3 : n' = n'') (h4 : i' = i'')
    (x : Ht q E n i) : (x.cast h1 h2).cast h3 h4 = x.cast (h1.trans h3) (h2.trans h4) := by sorry

alias «LateralTheory».«KummerTheory».«cast_cast'» := P2M_LateralTheory_KummerTheory_cast_cast__5c759a363580
