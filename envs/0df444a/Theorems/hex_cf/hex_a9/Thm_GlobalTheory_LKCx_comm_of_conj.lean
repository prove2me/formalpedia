-- Prove2me | Theorems.hex_cf.hex_a9.Thm_GlobalTheory_LKCx_comm_of_conj
-- name    : GlobalTheory.LKCx.comm_of_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:02.523896+00:00
-- url     : https://prove2.me/theorems/cfa92eac-41ac-5251-8b59-57f4e1d3042e
-- title:
--   LKCx: comm of conj
-- statement:
--   The LKCx construction uses the comm of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularElementSeparableMinpoly.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularElementSeparableMinpoly.lean#L21-L28

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_8d.hex_1a.Def_GroundTheory_Brauer_Splitting
import Definitions.hex_77.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootEquivMk
import Definitions.hex_34.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularElementSeparableMinpoly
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
open GlobalTheory GlobalTheory.LKCx

theorem GlobalTheory.LKCx.comm_of_conj {A : Type*} [Monoid A] (U : Aˣ) (e : A)
    (h : ∀ a b : A, Commute a ((U : A) * e * ↑U⁻¹) → Commute b ((U : A) * e * ↑U⁻¹) → Commute a b)
    (a b : A) (ha : Commute a e) (hb : Commute b e) : Commute a b := by sorry
