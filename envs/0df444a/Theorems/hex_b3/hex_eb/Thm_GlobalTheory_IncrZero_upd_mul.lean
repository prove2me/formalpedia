-- Prove2me | Theorems.hex_b3.hex_eb.Thm_GlobalTheory_IncrZero_upd_mul
-- name    : GlobalTheory.IncrZero.upd_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:10:00.135536+00:00
-- url     : https://prove2.me/theorems/b3eb4657-3224-5a79-9c64-f10b6dee02a0
-- title:
--   Incr Zero: upd mul
-- statement:
--   The Incr Zero construction uses the upd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegerExponentSectionEqZeroOfIncreasingFlag.lean#L191-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegerExponentSectionEqZeroOfIncreasingFlag.lean#L191-L196

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionEqZeroOfIncreasingFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IncrZero
open Formalism.L2.Pj LaurentPolynomial
open Classical
open AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.FlagTan GlobalTheory.AllWt LaurentPolynomial
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {S : Type} [CommRing S]

theorem GlobalTheory.IncrZero.upd_mul (τ : E →+* ℂ) (M N : Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) S) :
    (fun τ' => upd τ M τ' * upd τ N τ') = upd τ (M * N) := by sorry
