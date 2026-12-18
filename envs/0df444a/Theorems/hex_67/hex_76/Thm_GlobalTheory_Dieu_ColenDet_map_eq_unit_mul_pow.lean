-- Prove2me | Theorems.hex_67.hex_76.Thm_GlobalTheory_Dieu_ColenDet_map_eq_unit_mul_pow
-- name    : GlobalTheory.Dieu.ColenDet.map_eq_unit_mul_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:28:35.016264+00:00
-- url     : https://prove2.me/theorems/6776a5bc-9a65-5987-9a62-016119c6dfac
-- title:
--   Colen Det: map eq unit mul pow
-- statement:
--   The Colen Det construction uses the map eq unit mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittVectorColengthRangeEqDetValuation.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittVectorColengthRangeEqDetValuation.lean#L10-L14

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_96.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthQuotRangeEqAddValDet
import Definitions.hex_2b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittVectorColengthRangeEqDetValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.ColenDet

theorem GlobalTheory.Dieu.ColenDet.map_eq_unit_mul_pow {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (ψ : ℤ_[p] →+* WittVector p k) {x : ℤ_[p]} (hx : x ≠ 0) :
    ψ x = ψ (PadicInt.unitCoeff hx : ℤ_[p]) * (p : WittVector p k) ^ x.valuation := by sorry
