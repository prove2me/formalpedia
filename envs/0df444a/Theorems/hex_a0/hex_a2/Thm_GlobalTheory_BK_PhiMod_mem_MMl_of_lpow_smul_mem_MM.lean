-- Prove2me | Theorems.hex_a0.hex_a2.Thm_GlobalTheory_BK_PhiMod_mem_MMl_of_lpow_smul_mem_MM
-- name    : GlobalTheory.BK.PhiMod.mem_MMl_of_lpow_smul_mem_MM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:26:14.273442+00:00
-- url     : https://prove2.me/theorems/a0a2339e-202a-531e-a6c2-50bbc856dceb
-- title:
--   Phi Mod: mem MMl of lpow smul mem MM
-- statement:
--   The Phi Mod construction uses the mem MMl of lpow smul mem MM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiMemInvertedLattice.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiMemInvertedLattice.lean#L28-L33

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Definitions.hex_8c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiMemInvertedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix
open GlobalTheory GlobalTheory.BK
open GlobalTheory.BK.PhiMod
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NeZero a]

theorem GlobalTheory.BK.PhiMod.mem_MMl_of_lpow_smul_mem_MM (P : PhiMod O K l e a ι) {w : Vec K a ι} (N : ℕ)
    (h : (l : K) ^ N • w ∈ P.MM) : w ∈ P.MMl := by sorry
