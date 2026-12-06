-- Prove2me | Theorems.hex_54.hex_d0.Thm_UpperTheory_V_Pa_mem_Zl
-- name    : UpperTheory.V.Pa.mem_Zl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T22:40:16.680897+00:00
-- url     : https://prove2.me/theorems/54d0beb6-6ea7-5210-8e0d-2d0104f74023
-- title:
--   Pa: mem Zl
-- statement:
--   The Pa construction uses the mem Zl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DegreeCountCohomology/IsDualPair.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DegreeCountCohomology/IsDualPair.lean#L38-L38

import Definitions.hex_e5.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_TaylorWilesObstructionBound
import Definitions.hex_a1.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_IsDualPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Pa
variable {R Γ M : Type} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M] (ρ : Representation R Γ M)
variable [TopologicalSpace Γ]

theorem UpperTheory.V.Pa.mem_Zl {z : Γ → M} : z ∈ Zl ρ ↔ IsLocallyConstant z ∧ ∀ g h, z (g * h) = z g + ρ g (z h) := by sorry
