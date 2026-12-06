-- Prove2me | Theorems.hex_59.hex_25.Thm_GlobalTheory_Cartier_exists_smul_mem_sections_of_regAt
-- name    : GlobalTheory.Cartier.exists_smul_mem_sections_of_regAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:52:09.941043+00:00
-- url     : https://prove2.me/theorems/5925ad26-e024-5df7-8321-a70d566d72e2
-- title:
--   Cartier: exists smul mem sections of reg At
-- statement:
--   The Cartier construction uses the exists smul mem sections of reg At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsLocallyGeneratedAffine.lean#L43-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsLocallyGeneratedAffine.lean#L43-L71

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLocallyGeneratedAffine
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cartier
open SecPowLoc

theorem GlobalTheory.Cartier.exists_smul_mem_sections_of_regAt : ∀ (X : Scheme.{0}) [IsIntegral X] [IsAffine X] (D : CartierDiv X)
    (x : X) (g : X.functionFieldˣ), D.IsEqn x g → ∀ f : X.functionField, RegAt x (f * g) →
    ∃ s : Γ(X, ⊤), x ∈ X.basicOpen s ∧ s • f ∈ D.sections := by sorry
