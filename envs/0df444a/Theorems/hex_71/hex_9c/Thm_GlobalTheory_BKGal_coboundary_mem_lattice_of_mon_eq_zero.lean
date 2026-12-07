-- Prove2me | Theorems.hex_71.hex_9c.Thm_GlobalTheory_BKGal_coboundary_mem_lattice_of_mon_eq_zero
-- name    : GlobalTheory.BKGal.coboundary_mem_lattice_of_mon_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:55.370682+00:00
-- url     : https://prove2.me/theorems/719c156f-519e-5cdc-afd2-f08c19a74820
-- title:
--   BKGal: coboundary mem lattice of mon eq zero
-- statement:
--   The BKGal construction uses the coboundary mem lattice of mon eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisCoboundaryMemLatticeInvLOfMonodromyEqZero.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisCoboundaryMemLatticeInvLOfMonodromyEqZero.lean#L10-L13

import Mathlib
import Definitions.hex_dc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowSmulEqTmulOfFrobeniusFixedFilZeroStatement
import Definitions.hex_dd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisCoboundaryFrobeniusFixedStatement
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisActionSubMemFiltrationZeroOfMonodromyStatement
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisCoboundaryMemLatticeInvLOfMonodromyEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKGal

theorem GlobalTheory.BKGal.coboundary_mem_lattice_of_mon_eq_zero : GlobalTheory.Published.FontaineBcris → ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] [TameDescentExponentData K l e a] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e), l ≠ 2 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (η H : ℕ) (D : BKDat O K l e a ι η H) (T : LocLat (Gl l) ℚ_[l] K O) (R : GalDat t ϖ (sQ l) D T), ∀ y ∈ D.Y, D.Mon y = 0 → ∀ b, R.IsPotential y b → ∀ g : Gl l, sQ l g ∈ GK (ϖ.field a) → ∃ (n : ℕ) (x : ↥T.L.T), (l : O) ^ n • (actB (sQ l) T g b - b) = (1 : OB l O) ⊗ₜ[O] x := by sorry
