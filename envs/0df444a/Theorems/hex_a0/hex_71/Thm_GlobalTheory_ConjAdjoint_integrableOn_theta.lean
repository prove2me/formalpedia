-- Prove2me | Theorems.hex_a0.hex_71.Thm_GlobalTheory_ConjAdjoint_integrableOn_theta
-- name    : GlobalTheory.ConjAdjoint.integrableOn_theta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:04:07.079761+00:00
-- url     : https://prove2.me/theorems/a07189b7-bd3f-593f-984b-8a7630d16830
-- title:
--   Conj Adjoint: integrable On theta
-- statement:
--   The Conj Adjoint construction uses the integrable On theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointConjugateThetaLiftEqVectorValuedLift.lean#L41-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointConjugateThetaLiftEqVectorValuedLift.lean#L41-L57

import Mathlib
import Definitions.hex_26.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ConjScalarAtOf
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_d1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSection
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_a8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicLiftDatumOfConjugateLiftDatumStatement
import Definitions.hex_06.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsMultIPOfModel
import Definitions.hex_72.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearLift
import Definitions.hex_d8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOfClassSums
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_b8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralGoodProjectorMovePeterssonStatement
import Definitions.hex_4e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelLeftInvariantRationalUnitaryStatement
import Definitions.hex_d3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExtendRestrictionFinitePointsEqStatement
import Definitions.hex_12.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointConjugateThetaLiftEqVectorValuedLift
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_c1.hex_40.Thm_GlobalTheory_DefiniteQuotient_integrableOn_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjAdjoint

theorem GlobalTheory.ConjAdjoint.integrableOn_theta {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
    (hI : GlobalTheory.LiftRows.InnerProductFormulaC R F) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (s : ℂ ≃+* ℂ)
    (m : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (μ' η' : (AE D)ˣ →* Circle)
    (ω : GA D (Vc D i) × GA D (Wc D i) →* Module.End ℂ (WO (Vc D i) (Wc D i) → ℂ))
    (B : D.what₂.Tau → Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) ℂ) (f₀ f : WO (Vc D i) (Wc D i) → ℂ) (c : CoefA (Vc D i))
    (io : LowT (R.MW i σ) →ₗ[ℂ] c.W →ₗ[ℂ] PolF D (Wc D i).rank (Vc D i).rank)
    (hL : GlobalTheory.LiftRows.IsLiftDataC R F i A.μ0 σ s R.triv μ' η' m ω B f₀ f c io)
    (hM : IsMeasDef (Vc D i) (GlobalTheory.AdelicScalar.levV R i A.μ0 R.triv m) (R.νV i A.μ0) (R.fdV i A.μ0))
    (U : MMap (R.MW i σ)) (hU : U ∈ R.Wall i σ) (v : ∀ ρ, lowT (R.MW i σ) ρ) (h : GA D (Vc D i))
    (Q : PolF D (Wc D i).rank (Vc D i).rank) :
    IntegrableOn (fun g => Datum.thetaKO ω h g (GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues.ptAt R i σ B f Q) * starRingEnd ℂ (U (fun ρ => v ρ) g))
      (R.fdW i) (R.νW i) := by sorry
