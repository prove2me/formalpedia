-- Prove2me | Theorems.hex_cf.hex_69.Thm_GlobalTheory_CompanionTheory_PlaneSA_proj_inc_ne
-- name    : GlobalTheory.CompanionTheory.PlaneSA.proj_inc_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:55:08.862344+00:00
-- url     : https://prove2.me/theorems/cf69caf7-1f61-54d7-8faa-ac6e61d25965
-- title:
--   Plane SA: proj inc ne
-- statement:
--   The Plane SA construction uses the proj inc ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianPlaneStrongApprox.lean#L91-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianPlaneStrongApprox.lean#L91-L101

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

theorem GlobalTheory.CompanionTheory.PlaneSA.proj_inc_ne {u u' : Pl F} (h : u' ≠ u) (y : Kp u) : proj u' (inc u y) = 0 := by sorry
