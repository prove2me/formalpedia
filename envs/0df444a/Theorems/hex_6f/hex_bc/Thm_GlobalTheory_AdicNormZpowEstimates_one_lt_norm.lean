-- Prove2me | Theorems.hex_6f.hex_bc.Thm_GlobalTheory_AdicNormZpowEstimates_one_lt_norm
-- name    : GlobalTheory.AdicNormZpowEstimates.one_lt_norm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:40:26.168984+00:00
-- url     : https://prove2.me/theorems/6fbc2a0e-56db-57d6-9e01-083640673920
-- title:
--   Adic Norm Zpow Estimates: one lt norm
-- statement:
--   The Adic Norm Zpow Estimates construction uses the one lt norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NormNatCastLe.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NormNatCastLe.lean#L17-L19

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

theorem GlobalTheory.AdicNormZpowEstimates.one_lt_norm (v : HeightOneSpectrum (RingOfIntegers F)) :
    (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by sorry
