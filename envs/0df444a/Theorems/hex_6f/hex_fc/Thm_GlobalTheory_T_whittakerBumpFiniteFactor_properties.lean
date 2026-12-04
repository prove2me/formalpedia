-- Prove2me | Theorems.hex_6f.hex_fc.Thm_GlobalTheory_T_whittakerBumpFiniteFactor_properties
-- name    : GlobalTheory.T.whittakerBumpFiniteFactor_properties
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:11.621484+00:00
-- url     : https://prove2.me/theorems/6ffc737b-46f3-5b05-a3e2-4ad7a4f31ff1
-- title:
--   T: whittaker Bump Finite Factor properties
-- statement:
--   The T construction uses the whittaker Bump Finite Factor properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerBumpFiniteFactorPropertiesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerBumpFiniteFactorPropertiesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerBumpFiniteFactorProperties
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_19.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerBumpFiniteFactorPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.whittakerBumpFiniteFactor_properties : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ), (∀ u ∈ GlobalTheory.SmGL.unipB (Af E) (Fin n), u ∈ GroundTheory.Automorphic.AdelicGLn.integralFiniteGL E n → psiFin (GlobalTheory.Whittaker.superDiag u) = 1) → bumpFin (E := E) (n := n) 1 = 1 ∧ (∀ u ∈ GlobalTheory.SmGL.unipB (Af E) (Fin n), ∀ g, bumpFin (u * g) = psiFin (GlobalTheory.Whittaker.superDiag u) * bumpFin g) ∧ (∀ k ∈ GroundTheory.Automorphic.AdelicGLn.integralFiniteGL E n, ∀ g, bumpFin (g * k) = bumpFin g) ∧ ∀ g, bumpFin g ≠ 0 → ∃ u ∈ GlobalTheory.SmGL.unipB (Af E) (Fin n), u⁻¹ * g ∈ GroundTheory.Automorphic.AdelicGLn.integralFiniteGL E n := by sorry
