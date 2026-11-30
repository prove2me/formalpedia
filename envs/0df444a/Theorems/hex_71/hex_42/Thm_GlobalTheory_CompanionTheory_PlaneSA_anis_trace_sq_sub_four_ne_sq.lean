-- Prove2me | Theorems.hex_71.hex_42.Thm_GlobalTheory_CompanionTheory_PlaneSA_anis_trace_sq_sub_four_ne_sq
-- name    : GlobalTheory.CompanionTheory.PlaneSA.anis_trace_sq_sub_four_ne_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:08:43.486523+00:00
-- url     : https://prove2.me/theorems/71422b7f-a302-5b70-b4df-d7d6da5735f5
-- title:
--   Plane SA: anis trace sq sub four ne sq
-- statement:
--   The Plane SA construction uses the anis trace sq sub four ne sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionAnisotropicTrace.lean#L9-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionAnisotropicTrace.lean#L9-L28

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_c1.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionAnisotropicTrace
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA

theorem GlobalTheory.CompanionTheory.PlaneSA.anis_trace_sq_sub_four_ne_sq :
    ∀ {F K : Type} [Field F] [Field K] [Algebra F K] (d β : F), (2 : K) ≠ 0 →
      (∀ x : Q d β K, qn x = 0 → x = 0) → ∀ b : Q d β K, qn b = 1 → b.re ^ 2 ≠ 1 →
      ∀ r : K, r ^ 2 ≠ (2 * b.re) ^ 2 - 4 := by sorry
