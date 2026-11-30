-- Prove2me | Theorems.hex_d5.hex_04.Thm_GlobalTheory_Semicont_tensorKer_injective_of_retraction
-- name    : GlobalTheory.Semicont.tensorKer_injective_of_retraction
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:45:51.698049+00:00
-- url     : https://prove2.me/theorems/d504bdd9-b6f8-5a51-8f75-19f86f01fcc5
-- title:
--   Semicont: tensor Ker injective of retraction
-- statement:
--   The Semicont construction uses the tensor Ker injective of retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L152-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L152-L159

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
variable {R : Type*} [CommRing R] {M₀ M₁ M₂ : Type*} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

theorem GlobalTheory.Semicont.tensorKer_injective_of_retraction (S N : Type*) [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] (g : M₁ →ₗ[R] M₂)
    (r : M₁ →ₗ[R] LinearMap.ker g) (hr : r ∘ₗ (LinearMap.ker g).subtype = LinearMap.id) :
    Injective (LinearMap.tensorKer S N g) := by sorry
