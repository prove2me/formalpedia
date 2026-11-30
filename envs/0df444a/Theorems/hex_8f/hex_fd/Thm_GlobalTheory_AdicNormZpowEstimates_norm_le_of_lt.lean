-- Prove2me | Theorems.hex_8f.hex_fd.Thm_GlobalTheory_AdicNormZpowEstimates_norm_le_of_lt
-- name    : GlobalTheory.AdicNormZpowEstimates.norm_le_of_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:17:20.819867+00:00
-- url     : https://prove2.me/theorems/8ffde7dc-6914-41f9-b0dd-f4d1e783d7df
-- title:
--   Adic Norm Zpow Estimates: norm le of lt
-- statement:
--   The Adic Norm Zpow Estimates construction uses the norm le of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NormNatCastLe.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NormNatCastLe.lean#L21-L31

import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_52.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormNatCastLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AdicNormZpowEstimates
open IsDedekindDomain NumberField
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.AdicNormZpowEstimates.norm_le_of_lt (v : HeightOneSpectrum (RingOfIntegers F)) (y : v.adicCompletion F) (m : ℤ)
    (h : ‖y‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ (m + 1)) :
    ‖y‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ m := by sorry
