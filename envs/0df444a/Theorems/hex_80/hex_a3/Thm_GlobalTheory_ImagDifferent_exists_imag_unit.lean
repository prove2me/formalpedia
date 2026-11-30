-- Prove2me | Theorems.hex_80.hex_a3.Thm_GlobalTheory_ImagDifferent_exists_imag_unit
-- name    : GlobalTheory.ImagDifferent.exists_imag_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:08:20.49024+00:00
-- url     : https://prove2.me/theorems/80a36de4-9b04-56bb-9dbe-b04988dbd039
-- title:
--   Imag Different: exists imag unit
-- statement:
--   The Imag Different construction uses the exists imag unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseDifferentLocalUnit.lean#L94-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseDifferentLocalUnit.lean#L94-L141

import Mathlib
import Definitions.hex_4d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemInverseDifferentIdealPowRealIffUnramifiedCm
import Definitions.hex_9d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentLocalUnit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.ImagDifferent
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ImagDifferent.exists_imag_unit (σ : E →ₐ[F] E) (h : IsCMExt F E σ) [Algebra.Unramified (𝓞 F) (𝓞 E)]
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ y : 𝓞 E, σ (y : E) = -(y : E) ∧ ∃ s ∉ v.asIdeal, algebraMap (𝓞 F) (𝓞 E) s = y * y := by sorry
