-- Prove2me | Theorems.hex_9d.hex_54.Thm_GlobalTheory_CompanionTheory_LkSegFine2_two_le_jhMult_of_map
-- name    : GlobalTheory.CompanionTheory.LkSegFine2.two_le_jhMult_of_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:24:10.097732+00:00
-- url     : https://prove2.me/theorems/9d54858d-2722-5a76-b3af-60b567784739
-- title:
--   Lk Seg Fine2: two le jh Mult of map
-- statement:
--   The Lk Seg Fine2 construction uses the two le jh Mult of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/FineJacquetSegmentLengthTwo.lean#L28-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/FineJacquetSegmentLengthTwo.lean#L28-L61

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_99.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentTermInjective
import Definitions.hex_ed.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProductStatement
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_f8.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientCuspidalPermutationStatement
import Definitions.hex_2f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLength
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_68.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_FineJacquetSegmentLengthTwo
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LkSegFine2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LkSegFine2.two_le_jhMult_of_map {s N : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin N)
    {V W Y U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup U] [Module ℂ U]
    {B : Representation ℂ (GL (Fin N) k) V} (hB : IsSmooth B) {π : Representation ℂ (GL (Fin N) k) W}
    (f : B.IntertwiningMap π) (hf : Function.Surjective f) {Z : Representation ℂ (GL (Fin N) k) U}
    (ι : Z.IntertwiningMap B) (hι : Function.Injective ι) (h0 : ∀ z, f (ι z) = 0)
    {τ : Representation ℂ (Levi k fun a => Fin (d a)) Y} (hτ : τ.IsIrreducible)
    (h1 : IsSubquotient τ (jac e Z)) (h2 : IsSubquotient τ (jac e π)) :
    2 ≤ jhMult τ (jac e B) := by sorry
