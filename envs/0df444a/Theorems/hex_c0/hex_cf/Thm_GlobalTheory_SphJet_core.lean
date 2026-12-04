-- Prove2me | Theorems.hex_c0.hex_cf.Thm_GlobalTheory_SphJet_core
-- name    : GlobalTheory.SphJet.core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:06:05.816006+00:00
-- url     : https://prove2.me/theorems/c0cf7111-9482-5a10-a0b9-65eac8d48a8e
-- title:
--   Sph Jet: core
-- statement:
--   The Sph Jet construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestTypePositiveAndDecays.lean#L152-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestTypePositiveAndDecays.lean#L152-L176

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_5f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOne
import Definitions.hex_7e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KTypeExtendsHolomorphicComplexifiedK
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_18.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorusWeightVectorIffCartanWeightVector
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
import Definitions.hex_42.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DiscreteSeriesCoverIrreducibleUnitary
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsEqZeroOfNilStatement
import Definitions.hex_b2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompressedWordsGlWordJetRelationsOfNoTypesStatement
import Definitions.hex_f3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFlowCoeffEqOfTaylorSeriesStatement
import Definitions.hex_11.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsOfSchmidSystemJetsStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedDerivInnerExpEqWordJetFormsStatement
import Definitions.hex_a0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFunctionEquivalenceStatement
import Definitions.hex_ac.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeRootArrayHighestVectorCoeffEqZeroStatement
import Definitions.hex_45.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerKTypesPTensorStableUnderKStatement
import Definitions.hex_75.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FderivLeadingMinorPowerProductStrictUpperEqZeroStatement
import Definitions.hex_93.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnerFderivKAveragedMinorOperatorIntegralStatement
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHolomorphicLowestKTypeComplexifiedStatement
import Definitions.hex_07.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KAveragedMinorOperatorExpPosBoundAnalyticStatement
import Definitions.hex_69.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestTypePositiveAndDecays
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SphJet
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] {E : Fin n → Fin n → Module.End ℂ V} {u : V} {j : W →ₗᵢ[ℂ] V}
  {τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)} {w : W}

theorem GlobalTheory.SphJet.core {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {ι : V →ₗᵢ[ℂ] H} {h : ℝ}
    (hl : IsHCParam lam) (hh : GapAtLeast ε lam h) (hg : GapAtLeast ε lam (2 * n + 1))
    (hσ : IsURepOn (UJset ε) σ) (hder : DerTie ε σ E ι) (hE : GlRel E) (hUn : IsUnitary ε E) (hu : ‖u‖ = 1)
    (hhi : KHighest ε E (lowK ε lam) u) (hfin : FiniteDimensional ℂ (kSpan ε E u))
    (hK : IsKTypeOf ε σ (lowK ε lam) ((kSpan ε E u).map ι.toLinearMap))
    (hwt : IsWtOn (Kset ε) σ (lowK ε lam) (ι u))
    (hlow : ∀ a b : Fin n, a < b → ε a ≠ ε b → ∀ x : V, KHighest ε E (lowK ε lam - root a b) x → x = 0)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : inP ε X) {x : H} (hx : x ∈ (kSpan ε E u).map ι.toLinearMap) :
    0 ≤ ⟪x, σ (NormedSpace.exp X) x⟫_ℂ ∧ ∀ y ∈ (kSpan ε E u).map ι.toLinearMap,
      ‖⟪y, σ (NormedSpace.exp X) x⟫_ℂ‖ ≤ decHS h (rkR ε) (Real.sqrt (hs X)) * ‖x‖ * ‖y‖ := by sorry
