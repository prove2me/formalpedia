-- Prove2me | Theorems.hex_ad.hex_9c.Thm_GlobalTheory_exp_two_pi_I_div_mul_eq_stdAddChar_mul
-- name    : GlobalTheory.exp_two_pi_I_div_mul_eq_stdAddChar_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:15:48.059623+00:00
-- url     : https://prove2.me/theorems/ad9ccf99-6c7d-57b0-aa4c-c14e1de8894b
-- title:
--   Global Theory: exp two pi I div mul eq std Add Char mul
-- statement:
--   The Global Theory construction uses the exp two pi I div mul eq std Add Char mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpDivMulEqStdAddCharMulOfCoprime.lean#L9-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpDivMulEqStdAddCharMulOfCoprime.lean#L9-L42

import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OtherInstanceCharacterEqPsiSymmetricArgument
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedFiniteCharacterInverseExpTrace
import Definitions.hex_9e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpDivMulEqStdAddCharMulOfCoprime
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory

theorem GlobalTheory.exp_two_pi_I_div_mul_eq_stdAddChar_mul (p q : ℕ) [NeZero p] [NeZero q] (hpq : Nat.Coprime p q) (T : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (T : ℂ) / ((p * q : ℕ) : ℂ)) =
      ZMod.stdAddChar (((q : ZMod p))⁻¹ * (T : ZMod p)) *
        ZMod.stdAddChar (((p : ZMod q))⁻¹ * (T : ZMod q)) := by sorry
