-- Prove2me | Theorems.hex_5d.hex_ab.Thm_GlobalTheory_RayFieldCompare_heckeVal_eq
-- name    : GlobalTheory.RayFieldCompare.heckeVal_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:13:29.524056+00:00
-- url     : https://prove2.me/theorems/5dabf2d9-0c4f-5a23-89c0-7052e8191da8
-- title:
--   Ray Field Compare: hecke Val eq
-- statement:
--   The Ray Field Compare construction uses the hecke Val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L182-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L182-L186

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayFieldCompare
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors Pointwise
variable {K : Type} [Field K] [NumberField K]
variable (L : Type) [Field L] [NumberField L] [Algebra K L]

theorem GlobalTheory.RayFieldCompare.heckeVal_eq [IsAbelianGalois K L] {𝔭 : HeightOneSpectrum (𝓞 K)} (hu : UnramIn L 𝔭)
    {σ : L ≃ₐ[K] L} (hσ : IsFrob L 𝔭 σ) (χ : (L ≃ₐ[K] L) →* ℂˣ) : heckeVal L χ 𝔭 = χ σ := by sorry
