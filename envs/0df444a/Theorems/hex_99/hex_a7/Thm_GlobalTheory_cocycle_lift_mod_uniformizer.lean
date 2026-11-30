-- Prove2me | Theorems.hex_99.hex_a7.Thm_GlobalTheory_cocycle_lift_mod_uniformizer
-- name    : GlobalTheory.cocycle_lift_mod_uniformizer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:24:31.461108+00:00
-- url     : https://prove2.me/theorems/99a7800a-7682-4e6b-a220-a55dbfec36be
-- title:
--   Global Theory: cocycle lift mod uniformizer
-- statement:
--   The Global Theory construction uses the cocycle lift mod uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleEqAddUniformizerSmulAddCoboundary.lean#L7-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleEqAddUniformizerSmulAddCoboundary.lean#L7-L49

import Mathlib
import Definitions.hex_5d.hex_01.Def_ReciprocityTheory_GaloisValuations_SeparatedDvrSecondCohomologyMem
import Definitions.hex_f0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleEqAddUniformizerSmulAddCoboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
open GlobalTheory

theorem GlobalTheory.cocycle_lift_mod_uniformizer
    {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul O M] {G : Type} [Group G] [TopologicalSpace G]
    (ρ : Representation O G M) (hρ : ContAction ρ) (ϖ : O)
    (hemb : Topology.IsEmbedding (fun m : M => ϖ • m)) (s : Finset (Z1 ρ))
    (hs : ∀ c : Z1 ρ, ∃ i ∈ s, ∃ x : M, ∀ g, (c : G → M) g - (i : G → M) g - (ρ g x - x) ∈
      LinearMap.range (LinearMap.lsmul O M ϖ))
    (c : Z1 ρ) : ∃ (a : Z1 ρ → O) (c' : Z1 ρ) (x : M),
      (c : G → M) = ∑ i ∈ s, a i • (i : G → M) + ϖ • (c' : G → M) + d0 ρ x := by sorry
