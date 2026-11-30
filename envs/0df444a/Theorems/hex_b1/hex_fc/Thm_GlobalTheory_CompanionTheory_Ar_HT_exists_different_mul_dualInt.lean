-- Prove2me | Theorems.hex_b1.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_HT_exists_different_mul_dualInt
-- name    : GlobalTheory.CompanionTheory.Ar.HT.exists_different_mul_dualInt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:01:09.809545+00:00
-- url     : https://prove2.me/theorems/b1fca4c2-1b94-4b0a-81cc-ed3952aebf29
-- title:
--   HT: exists different mul dual Int
-- statement:
--   The HT construction uses the exists different mul dual Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DifferentGeneratorDualIntegral.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DifferentGeneratorDualIntegral.lean#L39-L48

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
open scoped nonZeroDivisors
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.Ar.HT.exists_different_mul_dualInt (x : 𝓞 E) (hx : x ∈ differentIdeal ℤ (𝓞 E))
    (k : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :
    ∃ z : 𝓞 E, (z : E) = (x : E) * dualInt E k := by sorry
