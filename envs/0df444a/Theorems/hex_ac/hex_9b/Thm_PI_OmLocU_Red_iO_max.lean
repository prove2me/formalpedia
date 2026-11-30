-- Prove2me | Theorems.hex_ac.hex_9b.Thm_PI_OmLocU_Red_iO_max
-- name    : PI.OmLocU.Red.iO_max
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:01:34.85193+00:00
-- url     : https://prove2.me/theorems/ac9b8be3-daa4-59d7-878a-6ec1e530e95c
-- title:
--   Red: i O max
-- statement:
--   The Red construction uses the i O max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/ThetaSpanHolds.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/ThetaSpanHolds.lean#L20-L24

import Mathlib
import Definitions.hex_f6.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ResAlgOfSpan
import Definitions.hex_2f.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ThetaSpanHolds
import Theorems.hex_ca.hex_fe.Thm_PI_VolStabSW_mem_O_iO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Red
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Formalism.UG
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))

theorem PI.OmLocU.Red.iO_max (p : 𝓞 F) (hp : p ∈ v.asIdeal) :
    (⟨iO v p, mem_O_iO v p⟩ : v.adicCompletionIntegers F) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by sorry
