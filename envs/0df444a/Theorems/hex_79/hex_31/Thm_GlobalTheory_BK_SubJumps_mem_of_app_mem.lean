-- Prove2me | Theorems.hex_79.hex_31.Thm_GlobalTheory_BK_SubJumps_mem_of_app_mem
-- name    : GlobalTheory.BK.SubJumps.mem_of_app_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:40:53.472934+00:00
-- url     : https://prove2.me/theorems/7931eeaa-2756-57ed-a093-34c6cfbb6b42
-- title:
--   Sub Jumps: mem of app mem
-- statement:
--   The Sub Jumps construction uses the mem of app mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinJumpsSubsetOfSplitMono.lean#L177-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinJumpsSubsetOfSplitMono.lean#L177-L201

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.SubJumps
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {η H : ℕ}

theorem GlobalTheory.BK.SubJumps.mem_of_app_mem {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ} (F : Hom P Q) (n : ℕ)
    (hΛ : ∀ τ : ZMod a, ∃ Λ : Matrix ι κ K⟦X⟧, (∀ i k, Λ i k ∈ A O K) ∧
      Λ * F.mat τ = (l : K) ^ n • (1 : Matrix ι ι K⟦X⟧))
    (k : ℤ) {v : Vec K a ι} (hv : F.app v ∈ shiftE l e k (Q.Mext (Rpi O K l e))) :
    v ∈ shiftE l e k (P.Mext (Rpi O K l e)) := by sorry
