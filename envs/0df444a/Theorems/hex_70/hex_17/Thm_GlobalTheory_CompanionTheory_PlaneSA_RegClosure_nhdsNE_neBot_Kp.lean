-- Prove2me | Theorems.hex_70.hex_17.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegClosure_nhdsNE_neBot_Kp
-- name    : GlobalTheory.CompanionTheory.PlaneSA.RegClosure.nhdsNE_neBot_Kp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:07:02.425066+00:00
-- url     : https://prove2.me/theorems/70171ea0-c1e4-581b-8d1e-d5bd641dc67c
-- title:
--   Reg Closure: nhds NE ne Bot Kp
-- statement:
--   The Reg Closure construction uses the nhds NE ne Bot Kp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportClosureRegularTrace.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportClosureRegularTrace.lean#L23-L34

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

theorem GlobalTheory.CompanionTheory.PlaneSA.RegClosure.nhdsNE_neBot_Kp : ∀ u : Pl F, (𝓝[≠] (0 : Kp u)).NeBot
  := by sorry
