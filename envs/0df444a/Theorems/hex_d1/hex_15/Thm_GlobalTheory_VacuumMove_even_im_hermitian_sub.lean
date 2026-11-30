-- Prove2me | Theorems.hex_d1.hex_15.Thm_GlobalTheory_VacuumMove_even_im_hermitian_sub
-- name    : GlobalTheory.VacuumMove.even_im_hermitian_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:20:32.030366+00:00
-- url     : https://prove2.me/theorems/d115ab2e-2e38-58b8-b2df-931519376fd6
-- title:
--   Vacuum Move: even im hermitian sub
-- statement:
--   The Vacuum Move construction uses the even im hermitian sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntertwinerSelfDualVacuumIsVacuum.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntertwinerSelfDualVacuumIsVacuum.lean#L17-L39

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_a6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniquenessStatement
import Definitions.hex_b1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuum
import Theorems.hex_21.hex_a0.Thm_Formalism_BasicNotions_Host_MuCond_even_im_hermitian_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.VacuumMove

theorem GlobalTheory.VacuumMove.even_im_hermitian_sub (a b c d u v x y m e : ℤ) (hm : 2 ∣ m) (he : e = 1 ∨ e = -1) (h1 : a + d = 1)
    (h2 : a ^ 2 + b * c - a + m = 0) (h3 : ¬ (2 ∣ u * a + v * c ∧ 2 ∣ u * b + v * d))
    (h4 : ¬ (2 ∣ u - (u * a + v * c) ∧ 2 ∣ v - (u * b + v * d))) :
    2 ∣ e * ((x * a + y * c) * y - (x * b + y * d) * x) + (-e) * (x * v - y * u) ↔ (2 ∣ x ∧ 2 ∣ y) := by sorry
