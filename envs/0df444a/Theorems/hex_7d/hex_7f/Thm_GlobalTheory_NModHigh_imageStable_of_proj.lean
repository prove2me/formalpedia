-- Prove2me | Theorems.hex_7d.hex_7f.Thm_GlobalTheory_NModHigh_imageStable_of_proj
-- name    : GlobalTheory.NModHigh.imageStable_of_proj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:35:52.12815+00:00
-- url     : https://prove2.me/theorems/7d7fc39f-ca4c-49bf-aa0c-7904d7c72109
-- title:
--   NMod High: image Stable of proj
-- statement:
--   The NMod High construction uses the image Stable of proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L280-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L280-L292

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
variable [Fact l.Prime]

theorem GlobalTheory.NModHigh.imageStable_of_proj {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ} (F : Hom P Q)
    {W : Submodule K (Vec K a κ)} (π : Vec K a κ →ₗ[K] Vec K a κ) (hπW : ∀ v, π v ∈ W)
    (hπ : ∀ v ∈ W, π v = v) (hI : ∀ v ∈ F.imL.restrictScalars O, π v ∈ F.imL.restrictScalars O)
    (hH : ∀ v ∈ MMHigh Q, π v ∈ MMHigh Q) (hW : ∀ v ∈ W, Q.conn v ∈ W) (h : ImageStable F ⊤) :
    ImageStable F W := by sorry
