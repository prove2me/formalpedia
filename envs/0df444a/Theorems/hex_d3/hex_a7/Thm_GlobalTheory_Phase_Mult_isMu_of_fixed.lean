-- Prove2me | Theorems.hex_d3.hex_a7.Thm_GlobalTheory_Phase_Mult_isMu_of_fixed
-- name    : GlobalTheory.Phase.Mult.isMu_of_fixed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:05:40.299911+00:00
-- url     : https://prove2.me/theorems/d3a79940-ba8d-5e9f-8522-321e7df941b3
-- title:
--   Mult: is Mu of fixed
-- statement:
--   The Mult construction uses the is Mu of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MultiplierSqMulDetUnitaryColumnChange.lean#L51-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MultiplierSqMulDetUnitaryColumnChange.lean#L51-L156

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariant
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplectic
import Definitions.hex_69.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledRowTestFunctionPropertiesStatement
import Definitions.hex_33.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ComplexPhaseCalculusRootOfUnity
import Definitions.hex_5f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergVacuumProjectionRootOfUnityPhasesStatement
import Definitions.hex_64.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalSymplecticUnitaryColumnsStatement
import Definitions.hex_2a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RootOfUnityPhaseVacuumSiegelThetaTransformStatement
import Definitions.hex_60.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MultiplierSqMulDetUnitaryColumnChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex GlobalTheory.SW GlobalTheory.Phase
open scoped ComplexConjugate Real
open GlobalTheory GlobalTheory.Phase GlobalTheory.Phase.Mult

theorem GlobalTheory.Phase.Mult.isMu_of_fixed {n g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel (Fin g))
    {s : Matrix ((Fin n × Fin g) ⊕ (Fin n × Fin g)) ((Fin n × Fin g) ⊕ (Fin n × Fin g)) ℚ}
    (hs : s ∈ Matrix.symplecticGroup (Fin n × Fin g) ℚ) (hfix : spAct s (blk n τ) = blk n τ)
    {d t : ℂ} (hd : (spDen s (blk n τ)).det * d = 1) (hd1 : ‖d‖ = 1) (ht : ‖t‖ = 1)
    {φ φ' : Matrix (Fin n) (Fin g) ℚ → ℂ} (hφ : PV φ) (hφ' : PV φ') (h0 : φ' ≠ 0)
    (H : ∀ ζ ζ' : Fin n × Fin g → ℂ, ζ' = ζ ᵥ* (spDen s (blk n τ))⁻¹ →
      cexp (π / 2 * ∑ k, (fun i => ζ' (k, i)) ⬝ᵥ (τ.map fun z => (z.im : ℂ))⁻¹ *ᵥ fun i => ζ' (k, i)) *
        thS φ' τ (fun k i => ζ' (k, i)) =
      t * (cexp (π / 2 * ∑ k, (fun i => ζ (k, i)) ⬝ᵥ (τ.map fun z => (z.im : ℂ))⁻¹ *ᵥ fun i => ζ (k, i)) *
        thS φ τ (fun k i => ζ (k, i)))) : IsMu (t ^ 2 * d) := by sorry
