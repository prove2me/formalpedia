-- Prove2me | Theorems.hex_ba.hex_c4.Thm_GlobalTheory_BK_phi_mem_MMl_of_mem_Y
-- name    : GlobalTheory.BK.phi_mem_MMl_of_mem_Y
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:11:40.584699+00:00
-- url     : https://prove2.me/theorems/bac46a77-f6cd-44ae-97dd-2e78c8f200f4
-- title:
--   BK: phi mem MMl of mem Y
-- statement:
--   The BK construction uses the phi mem MMl of mem Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiMemInvertedPrimeLatticeOfMemEisensteinInvaria.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiMemInvertedPrimeLatticeOfMemEisensteinInvaria.lean#L8-L29

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiMemInvertedPrimeLatticeOfMemEisensteinInvaria
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.BK

theorem GlobalTheory.BK.phi_mem_MMl_of_mem_Y : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), ∀ y ∈ D.Y, D.phi y ∈ D.MMl := by sorry
