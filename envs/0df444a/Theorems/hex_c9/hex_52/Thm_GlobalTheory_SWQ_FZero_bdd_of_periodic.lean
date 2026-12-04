-- Prove2me | Theorems.hex_c9.hex_52.Thm_GlobalTheory_SWQ_FZero_bdd_of_periodic
-- name    : GlobalTheory.SWQ.FZero.bdd_of_periodic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:24:31.523945+00:00
-- url     : https://prove2.me/theorems/c9520f64-27f1-54f6-bf5a-014a04ef49f8
-- title:
--   FZero: bdd of periodic
-- statement:
--   The FZero construction uses the bdd of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicPeriodicContinuousEqZeroOfFourierCoeff.lean#L150-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicPeriodicContinuousEqZeroOfFourierCoeff.lean#L150-L159

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_ae.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyRealSelfAnnihilatorAdeleCharacterStatement
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOneStatement
import Definitions.hex_22.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeff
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

theorem GlobalTheory.SWQ.FZero.bdd_of_periodic {K : Set (Fin N → AF F)} (hK : IsCompact K) (hKc : ∀ u, ∃ ξ, u - rat ξ ∈ K)
    (g : (Fin N → AF F) → ℂ) (hg : Continuous g) (hp : ∀ ξ u, g (rat ξ + u) = g u) :
    ∃ C, ∀ u, ‖g u‖ ≤ C := by sorry
