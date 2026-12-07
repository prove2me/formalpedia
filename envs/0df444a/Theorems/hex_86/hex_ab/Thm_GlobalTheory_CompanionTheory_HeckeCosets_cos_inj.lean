-- Prove2me | Theorems.hex_86.hex_ab.Thm_GlobalTheory_CompanionTheory_HeckeCosets_cos_inj
-- name    : GlobalTheory.CompanionTheory.HeckeCosets.cos_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:02.469672+00:00
-- url     : https://prove2.me/theorems/86ab9903-e6be-5abf-8cd5-1410ccf7a231
-- title:
--   Hecke Cosets: cos inj
-- statement:
--   The Hecke Cosets construction uses the cos inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L163-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L163-L193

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

theorem GlobalTheory.CompanionTheory.HeckeCosets.cos_inj {ϖ : Fˣ} {B : Finset F} (hR : Reps ϖ B) {i j : Option B}
    (h : (cos ϖ (i.map Subtype.val))⁻¹ * cos ϖ (j.map Subtype.val) ∈ integralGL F 2) : i = j := by sorry
