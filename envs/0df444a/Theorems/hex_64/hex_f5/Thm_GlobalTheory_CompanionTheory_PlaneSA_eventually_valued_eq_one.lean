-- Prove2me | Theorems.hex_64.hex_f5.Thm_GlobalTheory_CompanionTheory_PlaneSA_eventually_valued_eq_one
-- name    : GlobalTheory.CompanionTheory.PlaneSA.eventually_valued_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:08:08.448248+00:00
-- url     : https://prove2.me/theorems/64f5206c-dd06-5136-b52a-68d6d84fdc81
-- title:
--   Plane SA: eventually valued eq one
-- statement:
--   The Plane SA construction uses the eventually valued eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIntegralTraceAlmostAll.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIntegralTraceAlmostAll.lean#L11-L20

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_46.hex_18.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitNormFormAtOddPlace
import Definitions.hex_b0.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIntegralTraceAlmostAll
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

theorem GlobalTheory.CompanionTheory.PlaneSA.eventually_valued_eq_one {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    ∀ᶠ v in Filter.cofinite (α := HeightOneSpectrum (𝓞 F)),
      Valued.v (algebraMap F (v.adicCompletion F) x) = 1 := by sorry
