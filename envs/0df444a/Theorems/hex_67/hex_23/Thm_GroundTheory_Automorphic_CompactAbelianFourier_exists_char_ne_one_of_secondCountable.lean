-- Prove2me | Theorems.hex_67.hex_23.Thm_GroundTheory_Automorphic_CompactAbelianFourier_exists_char_ne_one_of_secondCountable
-- name    : GroundTheory.Automorphic.CompactAbelianFourier.exists_char_ne_one_of_secondCountable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:16:13.495349+00:00
-- url     : https://prove2.me/theorems/6723e5ba-3217-5317-b6ce-b80b5db82303
-- title:
--   Compact Abelian Fourier: exists char ne one of second Countable
-- statement:
--   The Compact Abelian Fourier construction uses the exists char ne one of second Countable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L419-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L419-L422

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

theorem GroundTheory.Automorphic.CompactAbelianFourier.exists_char_ne_one_of_secondCountable [SecondCountableTopology C] {g : C} (hg : g ≠ 1) :
    ∃ χ : C →ₜ* Circle, χ g ≠ 1 := by sorry
