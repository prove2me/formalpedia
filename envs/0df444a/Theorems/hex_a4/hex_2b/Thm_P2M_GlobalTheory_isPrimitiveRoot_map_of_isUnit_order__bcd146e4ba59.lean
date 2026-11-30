-- Prove2me | Theorems.hex_a4.hex_2b.Thm_P2M_GlobalTheory_isPrimitiveRoot_map_of_isUnit_order__bcd146e4ba59
-- name    : P2M_GlobalTheory_isPrimitiveRoot_map_of_isUnit_order__bcd146e4ba59
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:39:53.82965+00:00
-- url     : https://prove2.me/theorems/a42b611d-19a1-5016-978e-3dd3b2549982
-- title:
--   P2 M Global Theory is Primitive Root map of is Unit order  bcd146e4ba59: P2 M Global Theory is Primitive Root map of is Unit order  bcd146e4ba59
-- statement:
--   The P2 M Global Theory is Primitive Root map of is Unit order  bcd146e4ba59 construction uses the P2 M Global Theory is Primitive Root map of is Unit order  bcd146e4ba59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationRingRootOfUnityLiftReduce.lean#L6-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationRingRootOfUnityLiftReduce.lean#L6-L19

import Mathlib
import Definitions.hex_66.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingRootOfUnityLiftReduce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem P2M_GlobalTheory_isPrimitiveRoot_map_of_isUnit_order__bcd146e4ba59 {o K : Type} [CommRing o] [IsDomain o] [CommRing K] [IsDomain K]
    (φ : o →+* K) {m : ℕ} (hm : 0 < m) {q : o} (hq : IsPrimitiveRoot q m) (hu : IsUnit (m : o)) :
    IsPrimitiveRoot (φ q) m := by sorry

alias «GlobalTheory».«isPrimitiveRoot_map_of_isUnit_order'» := P2M_GlobalTheory_isPrimitiveRoot_map_of_isUnit_order__bcd146e4ba59
