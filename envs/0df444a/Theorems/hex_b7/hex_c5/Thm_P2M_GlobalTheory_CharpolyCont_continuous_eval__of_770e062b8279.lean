-- Prove2me | Theorems.hex_b7.hex_c5.Thm_P2M_GlobalTheory_CharpolyCont_continuous_eval__of_770e062b8279
-- name    : P2M_GlobalTheory_CharpolyCont_continuous_eval__of_770e062b8279
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:38.343456+00:00
-- url     : https://prove2.me/theorems/b7c55061-5a24-5ca2-ba23-bfd5842c7ba1
-- title:
--   P2 M Global Theory Charpoly Cont continuous eval  of 770e062b8279: P2 M Global Theory Charpoly Cont continuous eval  of 770e062b8279
-- statement:
--   The P2 M Global Theory Charpoly Cont continuous eval  of 770e062b8279 construction uses the P2 M Global Theory Charpoly Cont continuous eval  of 770e062b8279 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayP.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayP.lean#L10-L16

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_4c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CharpolyCont

theorem P2M_GlobalTheory_CharpolyCont_continuous_eval__of_770e062b8279 {X R : Type*} [TopologicalSpace X] [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {σ : Type*} (f : ℤ →+* R) (P : MvPolynomial σ ℤ) (x : X → σ → R)
    (hx : ∀ i, Continuous fun t => x t i) : Continuous fun t => MvPolynomial.eval₂ f (x t) P := by sorry

alias «GlobalTheory».«CharpolyCont».«continuous_eval₂_of» := P2M_GlobalTheory_CharpolyCont_continuous_eval__of_770e062b8279
