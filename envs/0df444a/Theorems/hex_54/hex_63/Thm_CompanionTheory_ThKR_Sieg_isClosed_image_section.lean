-- Prove2me | Theorems.hex_54.hex_63.Thm_CompanionTheory_ThKR_Sieg_isClosed_image_section
-- name    : CompanionTheory.ThKR.Sieg.isClosed_image_section
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:50:05.935193+00:00
-- url     : https://prove2.me/theorems/5463d0c9-12d5-4759-9f23-40704f2cf282
-- title:
--   Sieg: is Closed image section
-- statement:
--   The Sieg construction uses the is Closed image section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelHaar.lean#L171-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelHaar.lean#L171-L174

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_UnipotentAdelicQuotients_HaarProductClosedCompact
import Definitions.hex_8f.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarProductClosedCompactHolds
import Definitions.hex_c9.hex_fb.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Set
open scoped NNReal ENNReal Pointwise
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.Sieg
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {r : ℕ}

theorem CompanionTheory.ThKR.Sieg.isClosed_image_section {X : Type} [TopologicalSpace X] [T2Space X] (τ : X → Fin r → ℝ) (hτ : Continuous τ)
    (a : (Fin r → ℝ) → X) (ha : Continuous a) (h : ∀ t, τ (a t) = t) {D : Set (Fin r → ℝ)} (hD : IsClosed D) :
    IsClosed (a '' D) := by sorry
