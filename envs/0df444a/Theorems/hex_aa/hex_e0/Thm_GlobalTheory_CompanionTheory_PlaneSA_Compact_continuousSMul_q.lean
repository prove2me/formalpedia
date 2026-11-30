-- Prove2me | Theorems.hex_aa.hex_e0.Thm_GlobalTheory_CompanionTheory_PlaneSA_Compact_continuousSMul_q
-- name    : GlobalTheory.CompanionTheory.PlaneSA.Compact.continuousSMul_q
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:05:31.927149+00:00
-- url     : https://prove2.me/theorems/aae0d37d-6619-5a53-8eac-868b1646c10c
-- title:
--   Compact: continuous SMul q
-- statement:
--   The Compact construction uses the continuous SMul q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionClassNumberFinite.lean#L117-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionClassNumberFinite.lean#L117-L125

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6b.hex_c0.Def_GroundTheory_AutomorphicForms_Anisotropic
import Definitions.hex_61.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionClassNumberFinite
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Compact
variable {F : Type} [Field F] {d β : F} {R : Type} [CommRing R] [Algebra F R]

theorem GlobalTheory.CompanionTheory.PlaneSA.Compact.continuousSMul_q [TopologicalSpace R] [IsTopologicalRing R] : ContinuousSMul R (Q d β R) := by sorry
