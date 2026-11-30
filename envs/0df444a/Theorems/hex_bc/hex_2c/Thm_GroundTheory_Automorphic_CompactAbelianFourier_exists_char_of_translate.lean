-- Prove2me | Theorems.hex_bc.hex_2c.Thm_GroundTheory_Automorphic_CompactAbelianFourier_exists_char_of_translate
-- name    : GroundTheory.Automorphic.CompactAbelianFourier.exists_char_of_translate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:45:26.12975+00:00
-- url     : https://prove2.me/theorems/bc2c0f5c-3b12-5a08-8b53-a39b3bd6363c
-- title:
--   Compact Abelian Fourier: exists char of translate
-- statement:
--   The Compact Abelian Fourier construction uses the exists char of translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L20-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L20-L66

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]

theorem GroundTheory.Automorphic.CompactAbelianFourier.exists_char_of_translate {F : C → ℂ} (hF : Continuous F) {g : C} (hg : F 1 ≠ F g)
    (htr : ∀ h : C, ∃ c : ℂ, ∀ x, F (h * x) = c * F x) : ∃ χ : C →ₜ* Circle, χ g ≠ 1 := by sorry
