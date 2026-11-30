-- Prove2me | Theorems.hex_4b.hex_3f.Thm_GlobalTheory_Chamber_integrable_gamma_and_integral_exp_mul
-- name    : GlobalTheory.Chamber.integrable_gamma_and_integral_exp_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:41:17.620637+00:00
-- url     : https://prove2.me/theorems/4b3fbd90-50aa-46f0-ae34-9a8b616f02c6
-- title:
--   Chamber: integrable gamma and integral exp mul
-- statement:
--   The Chamber construction uses the integrable gamma and integral exp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GammaIntegralAlternatingSum.lean#L32-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GammaIntegralAlternatingSum.lean#L32-L82

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_55.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormulaStatement
import Definitions.hex_06.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaFunctionBoundedSupportStatement
import Definitions.hex_dc.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaIntegralAlternatingSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber

theorem GlobalTheory.Chamber.integrable_gamma_and_integral_exp_mul (k : ℕ) (P R : Finset (SV k)) (Y : A0 k) (hP : IsPar P) (hR : R ⊆ P) :
    Integrable (fun H : aMQ (aP P) R => gamP P R Y H) ∧ ∀ l ∈ generic k,
      ∫ H : aMQ (aP P) R, eL l H * gamP P R Y H =
        ∑ S ∈ between P R, (-1) ^ (P \ S).card * epsHat P S l * eps S R l * eL l (pr S Y - pr R Y) := by sorry
