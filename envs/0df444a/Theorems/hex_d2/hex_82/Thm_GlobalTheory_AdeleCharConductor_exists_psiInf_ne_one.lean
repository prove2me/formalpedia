-- Prove2me | Theorems.hex_d2.hex_82.Thm_GlobalTheory_AdeleCharConductor_exists_psiInf_ne_one
-- name    : GlobalTheory.AdeleCharConductor.exists_psiInf_ne_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:16:04.041477+00:00
-- url     : https://prove2.me/theorems/d282f535-194c-5667-a2e7-a06d55a7e929
-- title:
--   Adele Char Conductor: exists psi Inf ne one
-- statement:
--   The Adele Char Conductor construction uses the exists psi Inf ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicCharacterFrequenciesAndConductorProduct.lean#L52-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicCharacterFrequenciesAndConductorProduct.lean#L52-L72

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdeleCharConductor
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.AdeleCharConductor.exists_psiInf_ne_one {ψ : AddChar (AF F) ℂ} (h : IsCharAF F ψ) : ∃ x, psiInf F ψ x ≠ 1 := by sorry
