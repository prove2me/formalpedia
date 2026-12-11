-- Prove2me | Theorems.hex_5e.hex_e4.Thm_GlobalTheory_CRTFrame_exists_pow_intAt_div
-- name    : GlobalTheory.CRTFrame.exists_pow_intAt_div
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T16:41:29.930118+00:00
-- url     : https://prove2.me/theorems/5ee4bb43-a822-5d20-86dd-8792c7802e16
-- title:
--   CRTFrame: exists pow int At div
-- statement:
--   The CRTFrame construction uses the exists pow int At div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsVectorPrescribedResiduesInFrames.lean#L10-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsVectorPrescribedResiduesInFrames.lean#L10-L55

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_1b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsVectorPrescribedResiduesInFrames
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG
open GlobalTheory GlobalTheory.CRTFrame
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CRTFrame.exists_pow_intAt_div (P : HeightOneSpectrum (𝓞 E)) (M : 𝓞 E) (hM : M ≠ 0) :
    ∃ k : ℕ, ∀ z : 𝓞 E, z ∈ P.asIdeal ^ k →
      IntAt P ((algebraMap (𝓞 E) E M)⁻¹ * algebraMap (𝓞 E) E z) := by sorry
