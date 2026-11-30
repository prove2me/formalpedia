-- Prove2me | Theorems.hex_87.hex_19.Thm_GlobalTheory_QCoh_topologicalKrullDim_eq_iSup_closure
-- name    : GlobalTheory.QCoh.topologicalKrullDim_eq_iSup_closure
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:54:56.077482+00:00
-- url     : https://prove2.me/theorems/871976d2-ef66-52f5-8f85-2ba5ba578f1c
-- title:
--   QCoh: topological Krull Dim eq i Sup closure
-- statement:
--   The QCoh construction uses the topological Krull Dim eq i Sup closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/TopologicalKrullDimLeOfIrreducibleCloseds.lean#L691-L701
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/TopologicalKrullDimLeOfIrreducibleCloseds.lean#L691-L701

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct IsLocalRing
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {F G H : X.Modules} {U V : X.Opens}

theorem GlobalTheory.QCoh.topologicalKrullDim_eq_iSup_closure {T : Type*} [TopologicalSpace T] [QuasiSober T]
    {s : Set T} (hs : IsClosed s) :
    topologicalKrullDim s = ⨆ x ∈ s, topologicalKrullDim (closure {x} : Set T) := by sorry
