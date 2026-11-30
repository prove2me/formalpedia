-- Prove2me | Theorems.hex_d8.hex_10.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_eval_quartic
-- name    : GlobalTheory.CompanionTheory.PlaneSA.RegDense.eval_quartic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:06:57.139509+00:00
-- url     : https://prove2.me/theorems/d810782f-a9fc-53f3-9ff1-0cdf8e3269b5
-- title:
--   Reg Dense: eval quartic
-- statement:
--   The Reg Dense construction uses the eval quartic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L126-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L126-L130

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_48.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.RegDense
open scoped Polynomial

theorem GlobalTheory.CompanionTheory.PlaneSA.RegDense.eval_quartic {K : Type} [Field K] (A B D e : K) :
    (quartic A B D).eval e = (A * (1 + e ^ 2 * D) + 2 * e * B) ^ 2 - (1 - e ^ 2 * D) ^ 2 := by sorry
