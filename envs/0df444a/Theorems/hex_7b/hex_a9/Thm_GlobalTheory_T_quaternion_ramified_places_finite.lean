-- Prove2me | Theorems.hex_7b.hex_a9.Thm_GlobalTheory_T_quaternion_ramified_places_finite
-- name    : GlobalTheory.T.quaternion_ramified_places_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:11:34.391459+00:00
-- url     : https://prove2.me/theorems/7ba92305-f3ac-53ac-82de-e1d91ba7ae65
-- title:
--   T: quaternion ramified places finite
-- statement:
--   The T construction uses the quaternion ramified places finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRamifiedPlacesFiniteStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRamifiedPlacesFiniteStatement.lean#L9-L11

import Mathlib
import Definitions.hex_6c.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRamifiedPlacesFinite
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_c4.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRamifiedPlacesFiniteStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quaternion_ramified_places_finite : ∀ {F : Type} [Field F] [NumberField F] (d β : F), (∀ r : F, r ^ 2 ≠ d) → β ≠ 0 →
  {u : Pl F | ∀ x : Q d β (Kp u), qn x = 0 → x = 0}.Finite := by sorry
