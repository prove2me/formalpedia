-- Prove2me | Theorems.hex_ac.hex_90.Thm_GlobalTheory_TwistRowMul_lamQB_mul
-- name    : GlobalTheory.TwistRowMul.lamQB_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:41:05.07015+00:00
-- url     : https://prove2.me/theorems/ac9098c9-47f6-53d9-bcc6-e86874517809
-- title:
--   Twist Row Mul: lam QB mul
-- statement:
--   The Twist Row Mul construction uses the lam QB mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnLevelAtTwistPrime.lean#L120-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnLevelAtTwistPrime.lean#L120-L131

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOne
import Definitions.hex_86.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnLevelAtTwistPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.TwistRowMul
open GlobalTheory.TwistRowType
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]

theorem GlobalTheory.TwistRowMul.lamQB_mul {K : Type} [Field K] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (hq0 : q ≠ 0) (hq : (q : 𝓞 E) ∈ P.asIdeal)
    (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (kj n c : ℕ) {g g' : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hg : g ∈ LocE.JQ P q kj n c) (hg' : g' ∈ LocE.JQ P q kj n c) :
    LocE.lamQB ξ kj n (g * g').toLinearMap = LocE.lamQB ξ kj n g.toLinearMap * LocE.lamQB ξ kj n g'.toLinearMap := by sorry
