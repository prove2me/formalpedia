-- Prove2me | Theorems.hex_bd.hex_f5.Thm_GlobalTheory_BK_Descent_exists_mem_uPow_of_inertia
-- name    : GlobalTheory.BK.Descent.exists_mem_uPow_of_inertia
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:25:55.161043+00:00
-- url     : https://prove2.me/theorems/bdf5b74f-9f93-5b09-b1ad-36e7f77039c1
-- title:
--   Descent: exists mem u Pow of inertia
-- statement:
--   The Descent construction uses the exists mem u Pow of inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulDescentPhiMemLatticeOfOrbitBound.lean#L162-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulDescentPhiMemLatticeOfOrbitBound.lean#L162-L187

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
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
open GlobalTheory.BK.Descent
variable {P : PhiMod O K l e a ι} (Δ : Descent P)

theorem GlobalTheory.BK.Descent.exists_mem_uPow_of_inertia (r : ℕ) (hr : ∀ τ, ∀ c ∈ Δ.chars τ, frobPeriod l c ≤ r)
    {w : Vec K a ι} (hw : w ∈ uPow K a ι 1) (hinv : ∀ ζ, Δ.act (TameGal.inertia ζ) w = w) :
    ∃ s, s ≤ e ∧ e ≤ s * l ^ r ∧ w ∈ uPow K a ι s := by sorry
