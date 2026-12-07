-- Prove2me | Theorems.hex_cf.hex_2a.Thm_GlobalTheory_CompanionTheory_HeckeCosets_cos_none_inv_mul
-- name    : GlobalTheory.CompanionTheory.HeckeCosets.cos_none_inv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:11:56.0641+00:00
-- url     : https://prove2.me/theorems/cf2a83cc-3811-53a3-9795-791457dac949
-- title:
--   Hecke Cosets: cos none inv mul
-- statement:
--   The Hecke Cosets construction uses the cos none inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L60-L66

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

theorem GlobalTheory.CompanionTheory.HeckeCosets.cos_none_inv_mul (ϖ : Fˣ) (M : GL (Fin 2) F) :
    (((cos ϖ none)⁻¹ * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      !![M 0 0, M 0 1; (ϖ : F)⁻¹ * M 1 0, (ϖ : F)⁻¹ * M 1 1] := by sorry
