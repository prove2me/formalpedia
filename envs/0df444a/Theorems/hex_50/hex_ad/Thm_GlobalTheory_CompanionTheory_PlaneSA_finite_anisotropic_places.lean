-- Prove2me | Theorems.hex_50.hex_ad.Thm_GlobalTheory_CompanionTheory_PlaneSA_finite_anisotropic_places
-- name    : GlobalTheory.CompanionTheory.PlaneSA.finite_anisotropic_places
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:10:31.003592+00:00
-- url     : https://prove2.me/theorems/50adc769-f95c-5fd6-a6c2-67c85edb6d58
-- title:
--   Plane SA: finite anisotropic places
-- statement:
--   The Plane SA construction uses the finite anisotropic places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRamifiedPlacesFinite.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRamifiedPlacesFinite.lean#L20-L32

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
import Definitions.hex_6c.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRamifiedPlacesFinite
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

theorem GlobalTheory.CompanionTheory.PlaneSA.finite_anisotropic_places {F : Type} [Field F] [NumberField F] (d β : F)
    (hd : ∀ r : F, r ^ 2 ≠ d) (hβ : β ≠ 0) :
    {u : Pl F | ∀ x : Q d β (Kp u), qn x = 0 → x = 0}.Finite := by sorry
