-- Prove2me | Theorems.hex_7e.hex_2a.Thm_GlobalTheory_CompanionTheory_PlaneSA_proj_inc_same
-- name    : GlobalTheory.CompanionTheory.PlaneSA.proj_inc_same
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:55:09.83968+00:00
-- url     : https://prove2.me/theorems/7e2aa3b4-c10c-5fdd-9e84-3572d4d995a4
-- title:
--   Plane SA: proj inc same
-- statement:
--   The Plane SA construction uses the proj inc same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianPlaneStrongApprox.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianPlaneStrongApprox.lean#L85-L89

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
variable (F : Type) [Field F] [NumberField F]
variable {F}

theorem GlobalTheory.CompanionTheory.PlaneSA.proj_inc_same (u : Pl F) (y : Kp u) : proj u (inc u y) = y := by sorry
