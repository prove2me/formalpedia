-- Prove2me | Theorems.hex_ad.hex_6b.Thm_PositivityTheory_HtPt_Htat_HopfOrderFlatLocal_mul_mem_span_prodSpan_of_mem_span
-- name    : PositivityTheory.HtPt.Htat.HopfOrderFlatLocal.mul_mem_span_prodSpan_of_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:26:01.094247+00:00
-- url     : https://prove2.me/theorems/ad6b3d14-9924-4662-aeb0-f78f47243535
-- title:
--   Hopf Order Flat Local: mul mem span prod Span of mem span
-- statement:
--   The Hopf Order Flat Local construction uses the mul mem span prod Span of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopfDesc.lean#L87-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopfDesc.lean#L87-L118

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4c.hex_d4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatDesc
import Definitions.hex_87.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfDesc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.HopfOrderFlatLocal

theorem PositivityTheory.HtPt.Htat.HopfOrderFlatLocal.mul_mem_span_prodSpan_of_mem_span {R : Type} [CommRing R] {T : Type} [CommGroup T] {R' : Type} [CommRing R']
    (φ : R →+* R') (A : Subalgebra R (T → R)) {a b : T → R'}
    (ha : a ∈ Submodule.span R' {g : T → R' | ∃ f ∈ A, g = fun t => φ (f t)})
    (hb : b ∈ Submodule.span R' {g : T → R' | ∃ f ∈ A, g = fun t => φ (f t)}) :
    (fun z : T × T => a z.1 * b z.2) ∈
      Submodule.span R' {g : T × T → R' | ∃ n ∈ prodSpan A, g = fun i => φ (n i)} := by sorry
