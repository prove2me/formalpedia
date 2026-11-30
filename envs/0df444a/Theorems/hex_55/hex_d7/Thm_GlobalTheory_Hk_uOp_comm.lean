-- Prove2me | Theorems.hex_55.hex_d7.Thm_GlobalTheory_Hk_uOp_comm
-- name    : GlobalTheory.Hk.uOp_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:23:42.461941+00:00
-- url     : https://prove2.me/theorems/55d74f75-cc33-52df-9a1d-d8c29c1ee0d0
-- title:
--   Hk: u Op comm
-- statement:
--   The Hk construction uses the u Op comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumRangeMulEq.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumRangeMulEq.lean#L45-L48

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_ca.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixConjMemGamma1InterGamma0Level
import Definitions.hex_b0.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatriStatement
import Definitions.hex_e3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRangeMulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.uOp_comm (f : ℍ → ℂ) (q r : ℕ) (hq : 0 < q) (hr : 0 < r) :
    uOp q (uOp r f) = uOp r (uOp q f) := by sorry
