-- Prove2me | Theorems.hex_a3.hex_01.Thm_GlobalTheory_BK_PhiMod_mem_MM_of_l_approx
-- name    : GlobalTheory.BK.PhiMod.mem_MM_of_l_approx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:26:11.274963+00:00
-- url     : https://prove2.me/theorems/a3011693-b9c3-5847-9b88-a7bf1a902c00
-- title:
--   Phi Mod: mem MM of l approx
-- statement:
--   The Phi Mod construction uses the mem MM of l approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulDescentPhiMemLatticeOfOrbitBound.lean#L220-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulDescentPhiMemLatticeOfOrbitBound.lean#L220-L229

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulDescentPhiMemLatticeOfOrbitBound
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
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
open GlobalTheory.BK.PhiMod
variable (P : PhiMod O K l e a ι)

theorem GlobalTheory.BK.PhiMod.mem_MM_of_l_approx {w : Vec K a ι} (h : ∀ k : ℕ, ∃ s ∈ P.MM, ∀ m, ∃ g ∈ P.MM,
    w - (s + (l : K) ^ k • g) ∈ uPow K a ι m) : w ∈ P.MM := by sorry
