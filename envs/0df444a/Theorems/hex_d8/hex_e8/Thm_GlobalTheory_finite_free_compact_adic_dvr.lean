-- Prove2me | Theorems.hex_d8.hex_e8.Thm_GlobalTheory_finite_free_compact_adic_dvr
-- name    : GlobalTheory.finite_free_compact_adic_dvr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:35.299962+00:00
-- url     : https://prove2.me/theorems/d8e876f8-e896-43b3-8d52-e20fbeda4df5
-- title:
--   Global Theory: finite free compact adic dvr
-- statement:
--   The Global Theory construction uses the finite free compact adic dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteFreeModuleCompactAdicDvr.lean#L7-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteFreeModuleCompactAdicDvr.lean#L7-L56

import Mathlib
import Definitions.hex_61.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFreeModuleCompactAdicDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing

theorem GlobalTheory.finite_free_compact_adic_dvr
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O] (hadic : IsAdic (IsLocalRing.maximalIdeal O))
    {M : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul O M] [T2Space M] [Module.Free O M] [Module.Finite O M]
    (ϖ : O) (hϖ : Irreducible ϖ) :
    CompactSpace M ∧ IsOpen (LinearMap.range (LinearMap.lsmul O M ϖ) : Set M) ∧
      Topology.IsClosedEmbedding (fun m : M => ϖ • m) := by sorry
