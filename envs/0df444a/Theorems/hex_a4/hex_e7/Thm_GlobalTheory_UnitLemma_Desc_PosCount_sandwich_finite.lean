-- Prove2me | Theorems.hex_a4.hex_e7.Thm_GlobalTheory_UnitLemma_Desc_PosCount_sandwich_finite
-- name    : GlobalTheory.UnitLemma.Desc.PosCount.sandwich_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:14:02.023959+00:00
-- url     : https://prove2.me/theorems/a4e77e30-7c37-5b61-a545-93f4817e706e
-- title:
--   Pos Count: sandwich finite
-- statement:
--   The Pos Count construction uses the sandwich finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLatticesIdempotentPositionBounded.lean#L58-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLatticesIdempotentPositionBounded.lean#L58-L82

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_f7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraEtaleOfSeparableCharpolyMulLeft
import Definitions.hex_2c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralClosureFgFiniteEtaleDvr
import Definitions.hex_28.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLatticesIdempotentPositionBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc Polynomial
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc GlobalTheory.UnitLemma.Desc.PosCount
variable (K : UQ) (B : InvAlg K)

theorem GlobalTheory.UnitLemma.Desc.PosCount.sandwich_finite (hR : (Subalgebra.toSubmodule (integralClosure K.O B.A)).FG) {a : K.O} (ha : a ≠ 0)
    (N : ℕ) : (Sandwich K B a N).Finite := by sorry
