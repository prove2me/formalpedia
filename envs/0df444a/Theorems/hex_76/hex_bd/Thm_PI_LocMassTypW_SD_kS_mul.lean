-- Prove2me | Theorems.hex_76.hex_bd.Thm_PI_LocMassTypW_SD_kS_mul
-- name    : PI.LocMassTypW.SD.kS_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:28:25.686397+00:00
-- url     : https://prove2.me/theorems/76bddf0d-40a6-4031-bc8a-dca2067aec8a
-- title:
--   SD: k S mul
-- statement:
--   The SD construction uses the k S mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean#L106-L111

import Definitions.hex_51.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v)

theorem PI.LocMassTypW.SD.kS_mul {n : ℕ} (k₁ k₂ l₁ l₂ : Matrix (Fin n) (Fin n) (Fv F v)) :
    D.kS k₁ k₂ * D.kS l₁ l₂ = D.kS (k₁ * l₁) (k₂ * l₂) := by sorry
