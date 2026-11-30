-- Prove2me | Theorems.hex_8a.hex_b6.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegClosure_eq_of_qmap_proj
-- name    : GlobalTheory.CompanionTheory.PlaneSA.RegClosure.eq_of_qmap_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:06:47.115749+00:00
-- url     : https://prove2.me/theorems/8ab6cd51-87ab-51b8-8d91-0b8378480f84
-- title:
--   Reg Closure: eq of qmap proj
-- statement:
--   The Reg Closure construction uses the eq of qmap proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportClosureRegularTrace.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportClosureRegularTrace.lean#L50-L55

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_48.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDense
import Definitions.hex_d6.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportClosureRegularTrace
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.RegClosure
variable {F : Type} [Field F] [NumberField F] {d β : F}

theorem GlobalTheory.CompanionTheory.PlaneSA.RegClosure.eq_of_qmap_proj {x y : Q d β (AF F)} (h : ∀ u, qmap (proj u) x = qmap (proj u) y) : x = y := by sorry
