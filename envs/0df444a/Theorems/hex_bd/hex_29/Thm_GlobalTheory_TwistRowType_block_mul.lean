-- Prove2me | Theorems.hex_bd.hex_29.Thm_GlobalTheory_TwistRowType_block_mul
-- name    : GlobalTheory.TwistRowType.block_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:34:04.524394+00:00
-- url     : https://prove2.me/theorems/bd29b64c-83c7-5be5-a287-1335827969b5
-- title:
--   Twist Row Type: block mul
-- statement:
--   The Twist Row Type construction uses the block mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaQuotientCharMulInvEqOne.lean#L85-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaQuotientCharMulInvEqOne.lean#L85-L194

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TwistRowType
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]

theorem GlobalTheory.TwistRowType.block_mul (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (hq0 : q ≠ 0) (hq : (q : 𝓞 E) ∈ P.asIdeal) (kj n : ℕ)
    {g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)} (hg : g ∈ stabL E (n + 0) (stdAt E (n + 0) P))
    (hg' : g⁻¹ ∈ stabL E (n + 0) (stdAt E (n + 0) P)) (hp : g ∈ stabL E (n + 0) (LocE.parL P q kj n 0)) :
    (redHom P).mapMatrix (blockD P kj n hg * blockD P kj n hg') = 1 := by sorry
