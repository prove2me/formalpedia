-- Prove2me | Theorems.hex_4f.hex_a2.Thm_GlobalTheory_CMVal_Euler_inv_coord
-- name    : GlobalTheory.CMVal.Euler.inv_coord
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:01:53.80183+00:00
-- url     : https://prove2.me/theorems/4fa2c541-019c-4c6f-a314-797e3ee75916
-- title:
--   Euler: inv coord
-- statement:
--   The Euler construction uses the inv coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValIotaLeOfMem.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValIotaLeOfMem.lean#L40-L41

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFMulPosPrincipal
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValIotaLeOfMem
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
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.Euler
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CMVal.Euler.inv_coord (y : (Af E)ˣ) (P : HeightOneSpectrum (𝓞 E)) : ((y⁻¹ : (Af E)ˣ) : Af E) P = ((y : Af E) P)⁻¹ := by sorry
