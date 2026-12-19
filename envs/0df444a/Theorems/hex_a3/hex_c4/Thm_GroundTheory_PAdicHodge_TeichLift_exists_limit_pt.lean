-- Prove2me | Theorems.hex_a3.hex_c4.Thm_GroundTheory_PAdicHodge_TeichLift_exists_limit_pt
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_limit_pt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:08:29.015648+00:00
-- url     : https://prove2.me/theorems/a3c4f831-70f8-5e44-9b19-4aa419b11dd2
-- title:
--   Teich Lift: exists limit pt
-- statement:
--   The Teich Lift construction uses the exists limit pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L93-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L93-L201

import Mathlib
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} [CompleteSpace L] [IsAlgClosed L]

theorem GroundTheory.PAdicHodge.TeichLift.exists_limit_pt {r : ℝ} (ξ : ℕ → T.int) (hξ : ∀ J, T.IsPrimOne (ξ J)) (hr : ∀ J, T.ptRad (ξ J) = r)
    (q : ℕ → T.int) (hq : ∀ J, IsUnit (q J)) (z : ℕ → L) (V : ℕ → Γ) (hV : ∀ J, V J ∈ T.int)
    (hstep : ∀ J, ((ξ (J + 1) : T.int) : Γ) = ξ J * q J + T.teich (z J) * V J)
    (B : ℕ → ℝ) (hBanti : Antitone B) (hBlim : Tendsto B atTop (𝓝 0)) (hzB : ∀ J, ‖z J‖ ≤ B J)
    (hBr : B 0 < r ^ 2) :
    ∃ (η : T.int) (hη : T.IsPrimOne η), T.ptRad η = r ∧
      Tendsto (fun J => ‖T.ptE hη ((ξ J : T.int) : Γ)‖) atTop (𝓝 0) := by sorry
