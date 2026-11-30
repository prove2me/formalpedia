-- Prove2me | Theorems.hex_70.hex_81.Thm_GlobalTheory_BK_PhiMod_mem_MM_of_series
-- name    : GlobalTheory.BK.PhiMod.mem_MM_of_series
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:13:13.426287+00:00
-- url     : https://prove2.me/theorems/7081a3b6-6b2b-5029-b4ba-3d59ab742961
-- title:
--   Phi Mod: mem MM of series
-- statement:
--   The Phi Mod construction uses the mem MM of series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPhiModuleLatticeOfAdicSeriesPrimePowTerms.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPhiModuleLatticeOfAdicSeriesPrimePowTerms.lean#L11-L34

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_0c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPhiModuleLatticeOfAdicSeriesPrimePowTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Matrix

theorem GlobalTheory.BK.PhiMod.mem_MM_of_series (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K]
    [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime]
    [NormedAlgebra ℚ_[l] K] [NeZero e] (P : PhiMod O K l e a ι) :
    ∀ (w : Vec K a ι) (t : ℕ → Vec K a ι), (∀ n, ∃ v ∈ P.MM, t n = (l : K) ^ n • v) →
      (∀ m, w - ∑ n ∈ Finset.range m, t n ∈ uPow K a ι m) → w ∈ P.MM := by sorry
