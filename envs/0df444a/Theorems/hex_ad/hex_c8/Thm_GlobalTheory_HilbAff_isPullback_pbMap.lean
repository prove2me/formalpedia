-- Prove2me | Theorems.hex_ad.hex_c8.Thm_GlobalTheory_HilbAff_isPullback_pbMap
-- name    : GlobalTheory.HilbAff.isPullback_pbMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:31:58.609474+00:00
-- url     : https://prove2.me/theorems/adc8ec8e-5921-5918-be79-3add77706caa
-- title:
--   Hilb Aff: is Pullback pb Map
-- statement:
--   The Hilb Aff construction uses the is Pullback pb Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackPbMap.lean#L34-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackPbMap.lean#L34-L47

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_2e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackPbMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ}

theorem GlobalTheory.HilbAff.isPullback_pbMap {T T' : Scheme.{0}} (a : T' ⟶ T) (y : (functor A B r).obj (op T)) :
    IsPullback (pbMap a y) (proj ((functor A B r).map a.op y)) (proj y) a := by sorry
