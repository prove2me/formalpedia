-- Prove2me | Theorems.hex_9e.hex_46.Thm_GlobalTheory_GalStep_tail_step
-- name    : GlobalTheory.GalStep.tail_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:17:24.476303+00:00
-- url     : https://prove2.me/theorems/9e46cb6f-abc1-5667-96f2-8214d600c260
-- title:
--   Gal Step: tail step
-- statement:
--   The Gal Step construction uses the tail step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanOfPowMul.lean#L148-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanOfPowMul.lean#L148-L221

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.GalStep
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O]
variable {a : ℕ} [NeZero a] {e : ℕ} [NeZero e] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {K : Type} [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  [CompleteSpace K] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.GalStep.tail_step (P : PhiMod O K l e a ι) (hnz : ∀ y : OD l O, ED K t ϖ * y = 0 → y = 0)
    (hman : ∀ α : ℕ, (∀ v ∈ P.L, E K l e ^ α • v ∈ P.M) →
      ∀ w ∈ P.Mext (invL l (S O K e)), E K l e ^ α • P.xiExt w ∈ P.Man)
    (hdesc : ∀ (i : ℕ) (w : Vec K a ι), w ∈ P.Mext (invL l (S O K e)) →
      (fun τ j => descN K i (w τ j)) ∈ P.Mext (invL l (S O K e)))
    (α β₀ n : ℕ) (hα : ∀ v ∈ P.L, E K l e ^ α • v ∈ P.M) {m : Vec K a ι} (hm : m ∈ P.M)
    (hn : E K l e ^ n • P.EN m ∈ P.Man) {wx : Vec K a ι} (hwx : wx ∈ P.Mext (invL l (S O K e)))
    (hwxdef : P.xiExt wx = E K l e ^ (β₀ + n) • m) (j : ι)
    (hD1 : ED K t ϖ * YD t ϖ (E K l e ^ α • P.xiExt (fun τ k => descN K 1 (wx τ k))) j ∈
      Ideal.span {ED K t ϖ ^ (α + (β₀ + n))}) :
    YD t ϖ (E K l e ^ n • P.EN m) j ∈ Ideal.span {ED K t ϖ ^ n} := by sorry
