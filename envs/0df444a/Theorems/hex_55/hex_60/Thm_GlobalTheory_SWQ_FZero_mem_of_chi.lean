-- Prove2me | Theorems.hex_55.hex_60.Thm_GlobalTheory_SWQ_FZero_mem_of_chi
-- name    : GlobalTheory.SWQ.FZero.mem_of_chi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:23:14.241765+00:00
-- url     : https://prove2.me/theorems/5560da52-0ed6-5291-82cf-84a49a1246e3
-- title:
--   FZero: mem of chi
-- statement:
--   The FZero construction uses the mem of chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicPeriodicContinuousEqZeroOfFourierCoeff.lean#L165-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicPeriodicContinuousEqZeroOfFourierCoeff.lean#L165-L187

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_ae.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyRealSelfAnnihilatorAdeleCharacterStatement
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOneStatement
import Definitions.hex_22.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal ComplexConjugate Pointwise
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FZero
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem GlobalTheory.SWQ.FZero.mem_of_chi {ψ : AddChar (AF F) ℂ} {a : Fin N → F}
    (hann : ∀ x : AF F, (∀ ξ : F, ψ (x * algebraMap F (AF F) ξ) = 1) → ∃ ξ : F, x = algebraMap F (AF F) ξ)
    (ha : ∀ l, a l ≠ 0) (y : Fin N → AF F) (hy : ∀ ξ, ψ (-(Bd (AF F) a y (rat ξ))) = 1) : y ∈ Lat F N := by sorry
