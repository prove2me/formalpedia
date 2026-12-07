-- Prove2me | Theorems.hex_72.hex_26.Thm_GlobalTheory_CompanionTheory_HeckeCosets_det_cos_inv_mul
-- name    : GlobalTheory.CompanionTheory.HeckeCosets.det_cos_inv_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:50.343809+00:00
-- url     : https://prove2.me/theorems/72269200-d5f4-5714-abda-ee2ac50ab173
-- title:
--   Hecke Cosets: det cos inv mul
-- statement:
--   The Hecke Cosets construction uses the det cos inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L68-L73

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.HeckeCosets.det_cos_inv_mul (ϖ : Fˣ) (i : Option F) (M : GL (Fin 2) F) :
    (((cos ϖ i)⁻¹ * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det =
      (ϖ : F)⁻¹ * (M : Matrix (Fin 2) (Fin 2) F).det := by sorry
