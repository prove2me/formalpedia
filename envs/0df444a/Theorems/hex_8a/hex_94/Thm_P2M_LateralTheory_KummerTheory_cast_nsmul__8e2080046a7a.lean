-- Prove2me | Theorems.hex_8a.hex_94.Thm_P2M_LateralTheory_KummerTheory_cast_nsmul__8e2080046a7a
-- name    : P2M_LateralTheory_KummerTheory_cast_nsmul__8e2080046a7a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:14:01.229733+00:00
-- url     : https://prove2.me/theorems/8a949d8a-9dfa-402a-ae87-a737d4323aa6
-- title:
--   P2 M Lateral Theory Kummer Theory cast nsmul  8e2080046a7a: P2 M Lateral Theory Kummer Theory cast nsmul  8e2080046a7a
-- statement:
--   The P2 M Lateral Theory Kummer Theory cast nsmul  8e2080046a7a construction uses the P2 M Lateral Theory Kummer Theory cast nsmul  8e2080046a7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L77-L79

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

theorem P2M_LateralTheory_KummerTheory_cast_nsmul__8e2080046a7a (q : ℕ) {E : Spc} {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') (N : ℕ) (x : Ht q E n i) :
    (N • x).cast h1 h2 = N • x.cast h1 h2 := by sorry

alias «LateralTheory».«KummerTheory».«cast_nsmul'» := P2M_LateralTheory_KummerTheory_cast_nsmul__8e2080046a7a
