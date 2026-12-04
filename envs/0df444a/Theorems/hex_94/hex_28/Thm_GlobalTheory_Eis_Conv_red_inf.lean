-- Prove2me | Theorems.hex_94.hex_28.Thm_GlobalTheory_Eis_Conv_red_inf
-- name    : GlobalTheory.Eis.Conv.red_inf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:00.474196+00:00
-- url     : https://prove2.me/theorems/942839bc-c966-57a0-8b7e-832eda57afc5
-- title:
--   Conv: red inf
-- statement:
--   The Conv construction uses the red inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DetGramSmul.lean#L37-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DetGramSmul.lean#L37-L170

import Mathlib
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLinearIndependentOfRatIndependent
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_40.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdeleCoverModFieldShrunkCompactStatement
import Definitions.hex_ca.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SkewHermitianAdelicCoverOfAdeleCoverStatement
import Definitions.hex_5c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactAdelesRationalPointsFiniteEventuallyZeroStatement
import Definitions.hex_16.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TensorIdeleNormalizedAbsIdeleHalfAtInfinityStatement
import Definitions.hex_22.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableRpowOfFibreCardLeStatement
import Definitions.hex_3f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntGeneratorsCardEqOfIsLatticePiStatement
import Definitions.hex_c7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LinearIndependentVecMulOfSpanRatStatement
import Definitions.hex_4a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GramDetIndexSublatticeStatement
import Definitions.hex_3c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MatrixInvEntriesBoundedStatement
import Definitions.hex_57.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeAdelicMatrixIntegralTranslateStatement
import Definitions.hex_21.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCmAdeleSplitComplexFiniteAdelesStatement
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TotallyComplexSpanEmbeddingsAndFinrankStatement
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Module

theorem GlobalTheory.Eis.Conv.red_inf (E : Type) [Field E] [NumberField E] (R : Type) [NormedCommRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] (τ : E →+* R) (hτ : Submodule.span ℝ (Set.range τ) = ⊤) (hd : finrank ℝ R = finrank ℚ E)
    (n : ℕ) : ∃ (M : ℕ) (C : ℝ), 0 < M ∧ ∀ (Λ : Submodule (𝓞 E) (Fin n → E)), Submodule.IsLattice E Λ →
      ∀ g : GL (Fin n) R, ∃ (δ : GL (Fin n) E) (l : Fin n → ℤ) (c : GL (Fin n) R), (∀ i, δ.1 i ∈ Λ) ∧
        (∀ x ∈ Λ, ∃ y : Fin n → 𝓞 E, (M : E) • x = (fun i => (y i : E)) ᵥ* δ.1) ∧
        (∀ i j, ‖c.1 i j‖ ≤ C ∧ ‖c⁻¹.1 i j‖ ≤ C) ∧
        δ.1.map τ * g.1 = diagonal (fun i => algebraMap ℝ R (2 ^ l i)) * c.1 := by sorry
