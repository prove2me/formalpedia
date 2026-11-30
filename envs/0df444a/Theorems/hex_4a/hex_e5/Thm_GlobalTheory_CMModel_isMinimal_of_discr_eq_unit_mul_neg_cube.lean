-- Prove2me | Theorems.hex_4a.hex_e5.Thm_GlobalTheory_CMModel_isMinimal_of_discr_eq_unit_mul_neg_cube
-- name    : GlobalTheory.CMModel.isMinimal_of_discr_eq_unit_mul_neg_cube
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:27:10.800255+00:00
-- url     : https://prove2.me/theorems/4ae53e3e-a8c1-44fc-88ad-d2a889d7abc6
-- title:
--   CMModel: is Minimal of discr eq unit mul neg cube
-- statement:
--   The CMModel construction uses the is Minimal of discr eq unit mul neg cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMinimalOfDiscrEqUnitMulNegCube.lean#L12-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMinimalOfDiscrEqUnitMulNegCube.lean#L12-L63

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_6d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMinimalOfForallDivPowTwelve
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMinimalOfDiscrEqUnitMulNegCube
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
open GlobalTheory GlobalTheory.CMModel

theorem GlobalTheory.CMModel.isMinimal_of_discr_eq_unit_mul_neg_cube : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) (u : (w.valuationSubringAtPrime F)ˣ), (p : 𝓞 F) ∉ w.asIdeal ^ 3 → W.IsIntegral (w.valuationSubringAtPrime F) → W.Δ = ((u : w.valuationSubringAtPrime F) : F) * -(p : F) ^ 3 → W.IsMinimal (w.valuationSubringAtPrime F) := by sorry
