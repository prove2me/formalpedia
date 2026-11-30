-- Prove2me | Theorems.hex_9c.hex_c4.Thm_GroundTheory_LocalField_IsCharacter_comp_inv
-- name    : GroundTheory.LocalField.IsCharacter.comp_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:09:21.359308+00:00
-- url     : https://prove2.me/theorems/9cc48e23-f4ff-5f77-ac18-8a2d3877df67
-- title:
--   Is Character: comp inv
-- statement:
--   The Is Character construction uses the comp inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L18-L23

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
open scoped Classical
variable {G : Type*} [Group G]

theorem GroundTheory.LocalField.IsCharacter.comp_inv {χ : G → ℂ} (hχ : IsCharacter χ) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (σ : Representation ℂ G W), σ.character = fun g ↦ χ g⁻¹ := by sorry
