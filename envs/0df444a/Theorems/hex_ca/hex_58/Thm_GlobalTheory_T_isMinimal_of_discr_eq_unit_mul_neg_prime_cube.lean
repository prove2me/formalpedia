-- Prove2me | Theorems.hex_ca.hex_58.Thm_GlobalTheory_T_isMinimal_of_discr_eq_unit_mul_neg_prime_cube
-- name    : GlobalTheory.T.isMinimal_of_discr_eq_unit_mul_neg_prime_cube
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:08:02.470515+00:00
-- url     : https://prove2.me/theorems/ca58b136-8f16-55e6-8385-17fcba385c03
-- title:
--   T: is Minimal of discr eq unit mul neg prime cube
-- statement:
--   The T construction uses the is Minimal of discr eq unit mul neg prime cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMinimalOfDiscrEqUnitMulNegCubeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMinimalOfDiscrEqUnitMulNegCubeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMinimalOfDiscrEqUnitMulNegCube
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_b9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMinimalOfDiscrEqUnitMulNegCubeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isMinimal_of_discr_eq_unit_mul_neg_prime_cube : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) (u : (w.valuationSubringAtPrime F)ˣ), (p : 𝓞 F) ∉ w.asIdeal ^ 3 → W.IsIntegral (w.valuationSubringAtPrime F) → W.Δ = ((u : w.valuationSubringAtPrime F) : F) * -(p : F) ^ 3 → W.IsMinimal (w.valuationSubringAtPrime F) := by sorry
