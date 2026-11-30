-- Prove2me | Theorems.hex_77.hex_3b.Thm_P2M_GlobalTheory_CMVal_TrivAbove_inv_coord__0658409aa205
-- name    : P2M_GlobalTheory_CMVal_TrivAbove_inv_coord__0658409aa205
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:53:21.629866+00:00
-- url     : https://prove2.me/theorems/773bf2f7-8aba-51fe-b5fa-4de096b20663
-- title:
--   P2 M Global Theory CMVal Triv Above inv coord  0658409aa205: P2 M Global Theory CMVal Triv Above inv coord  0658409aa205
-- statement:
--   The P2 M Global Theory CMVal Triv Above inv coord  0658409aa205 construction uses the P2 M Global Theory CMVal Triv Above inv coord  0658409aa205 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepTrivialAbove.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepTrivialAbove.lean#L19-L21

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_19.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewiseStatement
import Definitions.hex_7b.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteOrderValuation_WeakApprox
import Definitions.hex_b2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepTrivialAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.TrivAbove
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_CMVal_TrivAbove_inv_coord__0658409aa205 (z : (Af E)ˣ) (w : HeightOneSpectrum (𝓞 E)) : (↑z⁻¹ : Af E) w = ((z : Af E) w)⁻¹ := by sorry

alias «GlobalTheory».«CMVal».«TrivAbove».«inv_coord'» := P2M_GlobalTheory_CMVal_TrivAbove_inv_coord__0658409aa205
