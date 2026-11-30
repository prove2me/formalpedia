-- Prove2me | Theorems.hex_83.hex_9e.Thm_GlobalTheory_NModHigh_imageStable_top_hom
-- name    : GlobalTheory.NModHigh.imageStable_top_hom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:22:19.405871+00:00
-- url     : https://prove2.me/theorems/839eac24-92e0-44be-962b-b12e6aac292a
-- title:
--   NMod High: image Stable top hom
-- statement:
--   The NMod High construction uses the image Stable top hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L517-L519
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L517-L519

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
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
  {η H : ℕ}

theorem GlobalTheory.NModHigh.imageStable_top_hom (hR : RingModHigh O K l e) {B₁ : BKDat O K l e a ι η H}
    {B₂ : BKDat O K l e a κ η H} (F : BKHom B₁ B₂) : ImageStable F.toHom ⊤ := by sorry
