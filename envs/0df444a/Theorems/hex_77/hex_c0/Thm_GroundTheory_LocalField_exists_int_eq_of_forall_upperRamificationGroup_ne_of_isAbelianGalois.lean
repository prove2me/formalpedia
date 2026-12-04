-- Prove2me | Theorems.hex_77.hex_c0.Thm_GroundTheory_LocalField_exists_int_eq_of_forall_upperRamificationGroup_ne_of_isAbelianGalois
-- name    : GroundTheory.LocalField.exists_int_eq_of_forall_upperRamificationGroup_ne_of_isAbelianGalois
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:31:28.41642+00:00
-- url     : https://prove2.me/theorems/77c087ef-4f5b-5aef-b766-a284a6ac83d8
-- title:
--   Local Field: exists int eq of forall upper Ramification Group ne of is Abelian Galois
-- statement:
--   The Local Field construction uses the exists int eq of forall upper Ramification Group ne of is Abelian Galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L15-L29

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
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
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GroundTheory.LocalField.exists_int_eq_of_forall_upperRamificationGroup_ne_of_isAbelianGalois
    {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M] [IsAbelianGalois K M] {v : ℝ}
    (h : ∀ w, v < w → upperRamificationGroup K M w ≠ upperRamificationGroup K M v) :
    ∃ m : ℤ, v = m := by sorry
