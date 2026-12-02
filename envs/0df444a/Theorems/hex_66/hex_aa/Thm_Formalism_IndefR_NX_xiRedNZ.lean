-- Prove2me | Theorems.hex_66.hex_aa.Thm_Formalism_IndefR_NX_xiRedNZ
-- name    : Formalism.IndefR.NX.xiRedNZ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:14:09.232323+00:00
-- url     : https://prove2.me/theorems/66aa7901-f4fd-5a92-8102-382cde7b8f6c
-- title:
--   NX: xi Red NZ
-- statement:
--   The NX construction uses the xi Red NZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/ImaginaryGeneratorMulDenominator.lean#L257-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/ImaginaryGeneratorMulDenominator.lean#L257-L258

import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
import Theorems.hex_9e.hex_a4.Thm_Formalism_IndefR_NX_NExpTied_xiRedNZ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable (D : D7)

theorem Formalism.IndefR.NX.xiRedNZ (D : D7) : XiRedNZ D := by sorry
