-- Prove2me | Theorems.hex_d8.hex_ec.Thm_GlobalTheory_CompanionTheory_HeckeCosets_sum_cos
-- name    : GlobalTheory.CompanionTheory.HeckeCosets.sum_cos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:29.555713+00:00
-- url     : https://prove2.me/theorems/d8ecd548-d446-5866-a685-14113b735256
-- title:
--   Hecke Cosets: sum cos
-- statement:
--   The Hecke Cosets construction uses the sum cos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L244-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L244-L248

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

theorem GlobalTheory.CompanionTheory.HeckeCosets.sum_cos (ϖ : Fˣ) (B : Finset F) (G : GL (Fin 2) F → ℂ) :
    ∑ i : Option B, G (cos ϖ (i.map Subtype.val)) = ∑ b ∈ B, G (upm ϖ b) + G (dg2 1 ϖ) := by sorry
