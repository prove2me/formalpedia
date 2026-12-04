-- Prove2me | Theorems.hex_4f.hex_3b.Thm_GroundTheory_ProfCoh_apply_eq_of_mem_rootsOfUnityFixing
-- name    : GroundTheory.ProfCoh.apply_eq_of_mem_rootsOfUnityFixing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:41:12.224717+00:00
-- url     : https://prove2.me/theorems/4f3bf59f-acc2-5334-b02d-001d0fdf8ef2
-- title:
--   Prof Coh: apply eq of mem roots Of Unity Fixing
-- statement:
--   The Prof Coh construction uses the apply eq of mem roots Of Unity Fixing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Trivial.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Trivial.lean#L42-L50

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

theorem GroundTheory.ProfCoh.apply_eq_of_mem_rootsOfUnityFixing {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep]
    [IsSepClosure K Ksep] {n : ℕ} [NeZero n] {σ : Gal(Ksep/K)} (hσ : σ ∈ rootsOfUnityFixing K Ksep n)
    {ζ : Ksep} (hζ : ζ ^ n = 1) : σ ζ = ζ := by sorry
