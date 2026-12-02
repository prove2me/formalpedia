-- Prove2me | Theorems.hex_c0.hex_74.Thm_GlobalTheory_CompanionTheory_PlaneSA_exists_isotropic_of_sq_sub_mul_sq
-- name    : GlobalTheory.CompanionTheory.PlaneSA.exists_isotropic_of_sq_sub_mul_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:10:12.305148+00:00
-- url     : https://prove2.me/theorems/c074e4cb-be41-5820-a169-e96eebd8a98b
-- title:
--   Plane SA: exists isotropic of sq sub mul sq
-- statement:
--   The Plane SA construction uses the exists isotropic of sq sub mul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRamifiedPlacesFinite.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRamifiedPlacesFinite.lean#L11-L18

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
import Definitions.hex_6c.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRamifiedPlacesFinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.CompanionTheory.PlaneSA.exists_isotropic_of_sq_sub_mul_sq {F K : Type} [Field F] [Field K] [Algebra F K] {d β : F} {x y : K}
    (h : x ^ 2 - algebraMap F K d * y ^ 2 = algebraMap F K β) :
    ∃ q : Q d β K, qn q = 0 ∧ q ≠ 0 := by sorry
