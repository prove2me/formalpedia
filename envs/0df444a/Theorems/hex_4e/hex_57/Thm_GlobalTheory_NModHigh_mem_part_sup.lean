-- Prove2me | Theorems.hex_4e.hex_57.Thm_GlobalTheory_NModHigh_mem_part_sup
-- name    : GlobalTheory.NModHigh.mem_part_sup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:22:21.224403+00:00
-- url     : https://prove2.me/theorems/4e57aec7-044e-4ed4-8ba0-ab8cd2034a2f
-- title:
--   NMod High: mem part sup
-- statement:
--   The NMod High construction uses the mem part sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L236-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L236-L243

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.NModHigh.mem_part_sup {W : Submodule K (Vec K a ι)} (π : Vec K a ι →ₗ[K] Vec K a ι)
    (hπW : ∀ v, π v ∈ W) (hπ : ∀ v ∈ W, π v = v) {V₁ V₂ : Submodule O (Vec K a ι)}
    (h₁ : ∀ v ∈ V₁, π v ∈ V₁) (h₂ : ∀ v ∈ V₂, π v ∈ V₂) {x : Vec K a ι} (hx : x ∈ V₁ ⊔ V₂)
    (hxW : x ∈ W) : x ∈ part W V₁ ⊔ part W V₂ := by sorry
