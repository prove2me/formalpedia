-- Prove2me | Theorems.hex_a1.hex_37.Thm_P2M_GlobalTheory_CMVal_LUnit_mul_coord__d04bed2d7e2b
-- name    : P2M_GlobalTheory_CMVal_LUnit_mul_coord__d04bed2d7e2b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:12:40.440437+00:00
-- url     : https://prove2.me/theorems/a137fee6-679f-5b09-9473-8e1420853696
-- title:
--   P2 M Global Theory CMVal LUnit mul coord  d04bed2d7e2b: P2 M Global Theory CMVal LUnit mul coord  d04bed2d7e2b
-- statement:
--   The P2 M Global Theory CMVal LUnit mul coord  d04bed2d7e2b construction uses the P2 M Global Theory CMVal LUnit mul coord  d04bed2d7e2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValCoordOfMemHatOUnits.lean#L123-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValCoordOfMemHatOUnits.lean#L123-L123

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFMulPosPrincipal
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_57.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegersOfMemHatO
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValCoordOfMemHatOUnits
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
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LUnit
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_CMVal_LUnit_mul_coord__d04bed2d7e2b (z z' : Af E) (w : HeightOneSpectrum (𝓞 E)) : (z * z') w = z w * z' w := by sorry

alias «GlobalTheory».«CMVal».«LUnit».«mul_coord'» := P2M_GlobalTheory_CMVal_LUnit_mul_coord__d04bed2d7e2b
