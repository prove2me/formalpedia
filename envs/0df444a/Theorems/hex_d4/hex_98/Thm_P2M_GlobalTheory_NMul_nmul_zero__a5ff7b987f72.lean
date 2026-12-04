-- Prove2me | Theorems.hex_d4.hex_98.Thm_P2M_GlobalTheory_NMul_nmul_zero__a5ff7b987f72
-- name    : P2M_GlobalTheory_NMul_nmul_zero__a5ff7b987f72
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:33:26.28932+00:00
-- url     : https://prove2.me/theorems/d4983d84-1bcf-5f2a-8428-b0bdf44c5811
-- title:
--   P2 M Global Theory NMul nmul zero  a5ff7b987f72: P2 M Global Theory NMul nmul zero  a5ff7b987f72
-- statement:
--   The P2 M Global Theory NMul nmul zero  a5ff7b987f72 construction uses the P2 M Global Theory NMul nmul zero  a5ff7b987f72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawNatMultipleAddMulLaws.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawNatMultipleAddMulLaws.lean#L15-L16

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_cf.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawPointsCommMonoidSubstHomStatement
import Definitions.hex_ae.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawNatMultipleAddMulLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NMul
variable {R : Type} [CommRing R] {d : ℕ}

theorem P2M_GlobalTheory_NMul_nmul_zero__a5ff7b987f72 (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) :
    nmul μ 0 = fun _ => 0 := by sorry

alias «GlobalTheory».«NMul».«nmul_zero'» := P2M_GlobalTheory_NMul_nmul_zero__a5ff7b987f72
