-- Prove2me | Theorems.hex_91.hex_6b.Thm_GroundTheory_ProfCoh_natCard_rootsOfUnity_of_ne_zero
-- name    : GroundTheory.ProfCoh.natCard_rootsOfUnity_of_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:41:20.185264+00:00
-- url     : https://prove2.me/theorems/916b1c31-fd6d-5a61-acbc-6ee28143c557
-- title:
--   Prof Coh: nat Card roots Of Unity of ne zero
-- statement:
--   The Prof Coh construction uses the nat Card roots Of Unity of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Trivial.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Trivial.lean#L61-L68

import Mathlib
import Definitions.hex_e6.hex_65.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_KummerOpen
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_8a.hex_39.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Trivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
attribute [local instance 2000] Rep.hV2
variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GroundTheory.ProfCoh.natCard_rootsOfUnity_of_ne_zero {p : ℕ} (hp : (p : K) ≠ 0) :
    Nat.card (rootsOfUnity p Ksep) = p := by sorry
