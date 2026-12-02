-- Prove2me | Theorems.hex_78.hex_76.Thm_Formalism_IndefR_NX_xiRed_cond
-- name    : Formalism.IndefR.NX.xiRed_cond
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:42:12.279777+00:00
-- url     : https://prove2.me/theorems/78761dae-8018-525e-b52d-b4c6250f5642
-- title:
--   NX: xi Red cond
-- statement:
--   The NX construction uses the xi Red cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/ImaginaryGeneratorMulDenominator.lean#L209-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/ImaginaryGeneratorMulDenominator.lean#L209-L224

import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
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

theorem Formalism.IndefR.NX.xiRed_cond (kv : Σ k : Fin 2, D.nd.PlG k) :
    ∃ x : ZMod (D.host.g kv.1), ∃ a c : 𝓞 D.host.E, c ∉ (pG D kv).asIdeal ∧ (a : D.host.E) = D.host.xi0 * c ∧
      ((x.val : 𝓞 D.host.E) * c - a) ∈ (pG D kv).asIdeal := by sorry
