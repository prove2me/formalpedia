-- Prove2me | Theorems.hex_5f.hex_11.Thm_GlobalTheory_Proof_eulerE_add_smul_mem_eisenstein_shift_graded_conn_mem_ext_Rpi
-- name    : GlobalTheory.Proof.eulerE_add_smul_mem_eisenstein_shift_graded.conn_mem_ext_Rpi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:30:49.728424+00:00
-- url     : https://prove2.me/theorems/5f1103b6-169b-51d2-9275-e3a2626c1397
-- title:
--   euler E add smul mem eisenstein shift graded: conn mem ext Rpi
-- statement:
--   The euler E add smul mem eisenstein shift graded construction uses the conn mem ext Rpi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EulerEAddSmulMemEisensteinShiftGraded.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EulerEAddSmulMemEisensteinShiftGraded.lean#L17-L29

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.eulerE_add_smul_mem_eisenstein_shift_graded
open PowerSeries GlobalTheory.BK
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
  {η H : ℕ}
omit [CompleteSpace K]

theorem GlobalTheory.Proof.eulerE_add_smul_mem_eisenstein_shift_graded.conn_mem_ext_Rpi (D : BKDat O K l e a ι η H) {y : Vec K a ι}
    (hy : y ∈ D.ext (Rpi O K l e)) : D.conn y ∈ D.ext (Rpi O K l e) := by sorry
