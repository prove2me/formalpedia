-- Prove2me | Theorems.hex_60.hex_2c.Thm_GlobalTheory_CompanionTheory_PlaneSA_norm_one_coords
-- name    : GlobalTheory.CompanionTheory.PlaneSA.norm_one_coords
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:08:23.901405+00:00
-- url     : https://prove2.me/theorems/602c9d03-cc79-568d-ae61-bf79dbc2dae0
-- title:
--   Plane SA: norm one coords
-- statement:
--   The Plane SA construction uses the norm one coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIntegralTraceAlmostAll.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIntegralTraceAlmostAll.lean#L22-L36

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_46.hex_18.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitNormFormAtOddPlace
import Definitions.hex_b0.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIntegralTraceAlmostAll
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

theorem GlobalTheory.CompanionTheory.PlaneSA.norm_one_coords {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {d β x y : K} (hd : d ≠ 0) (hβ : β ≠ 0)
    (hxy : β = x ^ 2 - d * y ^ 2) (t : K) :
    let m := ((t * 2⁻¹) ^ 2 - 1) * d⁻¹
    let r := (1 + m) * 2⁻¹
    let c := (m - 1) * 2⁻¹
    (t * 2⁻¹) ^ 2 - d * r ^ 2 - β * (-(c * y * d * β⁻¹)) ^ 2 + d * β * (c * x * β⁻¹) ^ 2 = 1 := by sorry
