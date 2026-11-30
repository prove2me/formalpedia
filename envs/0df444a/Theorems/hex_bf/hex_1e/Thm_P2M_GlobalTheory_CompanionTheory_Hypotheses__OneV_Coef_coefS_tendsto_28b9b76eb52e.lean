-- Prove2me | Theorems.hex_bf.hex_1e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_coefS_tendsto_28b9b76eb52e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_coefS_tendsto_28b9b76eb52e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:47:20.578529+00:00
-- url     : https://prove2.me/theorems/bf1e9d07-73b6-560f-9360-000a00a8f269
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef coef S tendsto 28b9b76eb52e: P2 M Global Theory Companion Theory Hypotheses  One V Coef coef S tendsto 28b9b76eb52e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef coef S tendsto 28b9b76eb52e construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef coef S tendsto 28b9b76eb52e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MeasurableSetIntF.lean#L33-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MeasurableSetIntF.lean#L33-L70

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_eb.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasurableSetIntF
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_coefS_tendsto_28b9b76eb52e (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (ψ : AddChar (AF F) ℂ) (hψ : IsCharAF F ψ)
    (dx : Measure (Fin 1 → Fin M → AF F ⊗[F] E)) (db : Measure (AF F))
    (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) (hI : Integrable (starT σ J ψ dx Φ) db) (t : F) :
    Filter.Tendsto (fun S => Coef.coefS σ J ψ dx db Φ t S) Filter.atTop (nhds (coefT σ J ψ dx db Φ t)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«coefS_tendsto» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_coefS_tendsto_28b9b76eb52e
