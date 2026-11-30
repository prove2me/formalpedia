-- Prove2me | Theorems.hex_b0.hex_e6.Thm_GroundTheory_LocalField_card_filter_mem_lowerRamificationGroup
-- name    : GroundTheory.LocalField.card_filter_mem_lowerRamificationGroup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:47:52.805252+00:00
-- url     : https://prove2.me/theorems/b0e60314-1365-5acb-a1a7-837d01dd792c
-- title:
--   Local Field: card filter mem lower Ramification Group
-- statement:
--   The Local Field construction uses the card filter mem lower Ramification Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L47-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L47-L66

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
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
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
open Classical

theorem GroundTheory.LocalField.card_filter_mem_lowerRamificationGroup {N : ℕ} (hN : lowerRamificationGroup K L N = ⊥)
    {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    ((Finset.range N).filter (fun i : ℕ ↦ σ ∈ lowerRamificationGroup K L i)).card =
      (lowerIndex K L σ).toNat := by sorry
