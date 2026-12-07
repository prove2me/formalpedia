-- Prove2me | Theorems.hex_88.hex_84.Thm_GlobalTheory_CompanionTheory_HeckeCosets_exists_match
-- name    : GlobalTheory.CompanionTheory.HeckeCosets.exists_match
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:38.997194+00:00
-- url     : https://prove2.me/theorems/8884ec11-9369-5991-93f2-97a8fde65df4
-- title:
--   Hecke Cosets: exists match
-- statement:
--   The Hecke Cosets construction uses the exists match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L229-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L229-L242

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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

theorem GlobalTheory.CompanionTheory.HeckeCosets.exists_match {ϖ₁ ϖ₂ : Fˣ} {B₁ B₂ : Finset F} (h₁ : Reps ϖ₁ B₁) (h₂ : Reps ϖ₂ B₂)
    {y : GL (Fin 2) F} (hy : y ∈ integralGL F 2) (i : Option B₁) :
    ∃ j : Option B₂, (cos ϖ₂ (j.map Subtype.val))⁻¹ * (y * cos ϖ₁ (i.map Subtype.val)) ∈
      integralGL F 2 := by sorry
