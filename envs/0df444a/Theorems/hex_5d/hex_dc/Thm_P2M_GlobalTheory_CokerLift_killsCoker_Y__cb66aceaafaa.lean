-- Prove2me | Theorems.hex_5d.hex_dc.Thm_P2M_GlobalTheory_CokerLift_killsCoker_Y__cb66aceaafaa
-- name    : P2M_GlobalTheory_CokerLift_killsCoker_Y__cb66aceaafaa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:27:09.846249+00:00
-- url     : https://prove2.me/theorems/5ddc3474-73d0-4dc1-b463-8b98ae29bf5d
-- title:
--   P2 M Global Theory Coker Lift kills Coker Y  cb66aceaafaa: P2 M Global Theory Coker Lift kills Coker Y  cb66aceaafaa
-- statement:
--   The P2 M Global Theory Coker Lift kills Coker Y  cb66aceaafaa construction uses the P2 M Global Theory Coker Lift kills Coker Y  cb66aceaafaa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KillsCokerAllOfKillsCokerPhiModuleLattice.lean#L139-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KillsCokerAllOfKillsCokerPhiModuleLattice.lean#L139-L146

import Mathlib
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
import Definitions.hex_f3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KillsCokerAllOfKillsCokerPhiModuleLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CokerLift
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fact l.Prime]

theorem P2M_GlobalTheory_CokerLift_killsCoker_Y__cb66aceaafaa [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
    {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ} {Δ₁ : Descent P} {Δ₂ : Descent Q}
    (F : Descent.Hom Δ₁ Δ₂) (n η : ℕ) (hY : KillsCoker F.app n (Δ₁.Y η) (Δ₂.Y η)) :
    KillsCoker F.app n (Δ₁.Y' η) (Δ₂.Y' η) := by sorry

alias «GlobalTheory».«CokerLift».«killsCoker_Y'» := P2M_GlobalTheory_CokerLift_killsCoker_Y__cb66aceaafaa
