-- Prove2me | Theorems.hex_ab.hex_8e.Thm_GlobalTheory_Proof_localCharacter_ne_zero_of_ne_zero_isUnit_reduction_of_valuation_eq_one
-- name    : GlobalTheory.Proof.localCharacter_ne_zero_of_ne_zero.isUnit_reduction_of_valuation_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:21:55.931699+00:00
-- url     : https://prove2.me/theorems/ab8eceb2-b676-5af1-943d-e7bc5da55fbb
-- title:
--   local Character ne zero of ne zero: is Unit reduction of valuation eq one
-- statement:
--   The local Character ne zero of ne zero construction uses the is Unit reduction of valuation eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalCharacterNeZeroOfNeZero.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalCharacterNeZeroOfNeZero.lean#L16-L26

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_9d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralPowerExpansion
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCharacterNeZeroOfNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.localCharacter_ne_zero_of_ne_zero
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.Proof.localCharacter_ne_zero_of_ne_zero.isUnit_reduction_of_valuation_eq_one (P : HeightOneSpectrum (𝓞 E)) {b : E} (hb : P.valuation E b = 1) :
    IsUnit (redP P b) := by sorry
