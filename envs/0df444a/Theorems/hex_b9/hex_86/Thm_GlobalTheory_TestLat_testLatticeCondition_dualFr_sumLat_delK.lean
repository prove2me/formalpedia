-- Prove2me | Theorems.hex_b9.hex_86.Thm_GlobalTheory_TestLat_testLatticeCondition_dualFr_sumLat_delK
-- name    : GlobalTheory.TestLat.testLatticeCondition_dualFr_sumLat_delK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:57:25.960134+00:00
-- url     : https://prove2.me/theorems/b98617bc-69f6-5d45-87fd-848e840ce530
-- title:
--   Test Lat: test Lattice Condition dual Fr sum Lat del K
-- statement:
--   The Test Lat construction uses the test Lattice Condition dual Fr sum Lat del K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MaxSlopeDualSumWeylLatticesLe.lean#L24-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MaxSlopeDualSumWeylLatticesLe.lean#L24-L75

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_19.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MaxSlopeLeLogOfIntegralHermitianFormStatement
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualLatticeIsLatticeAndHermitianDualStatement
import Definitions.hex_2d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PairingNormalisingConstantLogLeBoundStatement
import Definitions.hex_46.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualFormIntegralOnDualFr
import Definitions.hex_19.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedWeylLatticeHermitianDualityStatement
import Definitions.hex_05.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NablaDeltaOperatorLatticePreservedStatement
import Definitions.hex_8f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtNormMulWeylPairingIntegralSelfDualStatement
import Definitions.hex_fc.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumPairingGramMatrixValuesAndDefiniteStatement
import Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthogonalSumCoefficientLatticeIsLatticeAndDualStatement
import Definitions.hex_70.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MaxSlopeDualSumWeylLatticesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.TestLat

theorem GlobalTheory.TestLat.testLatticeCondition_dualFr_sumLat_delK : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (v₀ : InfinitePlace K), IsConjAt v₀ → ∀ (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (R : ℝ), 1 ≤ R → SpreadLe lam R → ∀ (G : ι → Matrix (Fin n) (Fin n) K), (∀ τ, IsDefGram (G τ)) → ∀ (C : Type) [Nonempty C] (M : C → ι → Submodule (𝓞 K) (Fin n → K)), (∀ c τ, IsSelfDualK (G τ) (M c τ)) → ∀ (N : ℕ) (e : Fin N ≃ C × VVIdx lam) (X : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ), IsMetric ((sumGram lam e G)⁻¹)ᵀ X → TestLatticeCondition N X (dualFr (sumLat lam e fun c => delK lam (M c))) (bound (Fintype.card ι) n R) := by sorry
