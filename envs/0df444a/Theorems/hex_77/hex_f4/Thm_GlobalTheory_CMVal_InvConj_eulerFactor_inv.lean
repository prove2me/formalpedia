-- Prove2me | Theorems.hex_77.hex_f4.Thm_GlobalTheory_CMVal_InvConj_eulerFactor_inv
-- name    : GlobalTheory.CMVal.InvConj.eulerFactor_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:56:45.073693+00:00
-- url     : https://prove2.me/theorems/77f464b3-fe88-5b24-8bc5-9f9ae8bc8fc8
-- title:
--   Inv Conj: euler Factor inv
-- statement:
--   The Inv Conj construction uses the euler Factor inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxReal.lean#L139-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxReal.lean#L139-L144

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_30.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsWeakApproxUnitFinitePlace
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_fb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal
noncomputable section
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.InvConj
open Formalism.L2.Host Formalism.L2.Host.CT
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CMVal.InvConj.eulerFactor_inv (χ : HChar E) (hχ : TrivOnF χ) (s : ℂ) (P : HeightOneSpectrum (𝓞 E)) :
    eulerFactor χ⁻¹ s P = eulerFactor χ s (plMap conjE P) := by sorry
