-- Prove2me | Theorems.hex_85.hex_56.Thm_GroundTheory_LocalField_artinConductor_eq_sum
-- name    : GroundTheory.LocalField.artinConductor_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:17:55.203462+00:00
-- url     : https://prove2.me/theorems/855614cc-c941-5f03-8441-b909e81a3dae
-- title:
--   Local Field: artin Conductor eq sum
-- statement:
--   The Local Field construction uses the artin Conductor eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L128-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L128-L143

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
omit [FiniteDimensional ℂ V]

theorem GroundTheory.LocalField.artinConductor_eq_sum (ρ : Representation ℂ (L ≃ₐ[K] L) V) {N : ℕ}
    (hN : lowerRamificationGroup K L N = ⊥) :
    artinConductor ρ = ∑ i ∈ Finset.range N,
      (Nat.card (lowerRamificationGroup K L i) / Nat.card (lowerRamificationGroup K L 0) : ℚ) *
        ((finrank ℂ V - finrank ℂ (invariants (ρ.comp (lowerRamificationGroup K L i).subtype)) : ℕ) : ℚ) := by sorry
