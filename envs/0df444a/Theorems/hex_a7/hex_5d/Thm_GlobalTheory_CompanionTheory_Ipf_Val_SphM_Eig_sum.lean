-- Prove2me | Theorems.hex_a7.hex_5d.Thm_GlobalTheory_CompanionTheory_Ipf_Val_SphM_Eig_sum
-- name    : GlobalTheory.CompanionTheory.Ipf.Val.SphM.Eig.sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:55:14.653609+00:00
-- url     : https://prove2.me/theorems/a75dcba3-fab7-5cb9-b680-39260c68a955
-- title:
--   Eig: sum
-- statement:
--   The Eig construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/SphericalVectorMemFixedRight.lean#L174-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/SphericalVectorMemFixedRight.lean#L174-L178

import Mathlib
import Definitions.hex_3d.hex_42.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocEval
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralGLCommensuratedDoubleCosetCardInvSymm
import Definitions.hex_19.hex_f1.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemHecke
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
import Definitions.hex_43.hex_fa.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_NeZeroOfIsUnifV
import Definitions.hex_58.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SphericalFunctionInvarianceProperties
import Definitions.hex_ec.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeneralLinearUnimodularHaar
import Definitions.hex_2f.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SphericalFunctionTranslateProportional
import Definitions.hex_e5.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BlockParabolicModulusIntegral
import Definitions.hex_43.hex_27.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_VolumeRankStratum
import Definitions.hex_b6.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicTestFunctionEquivariant
import Definitions.hex_8e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedZetaSumGLCosets
import Definitions.hex_a7.hex_42.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_LinActOneOneApply
import Definitions.hex_70.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ACo
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_34.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_GaussBinomialTwistedSumIdentity
import Definitions.hex_f9.hex_06.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_HeckeVecInverseTjSphericalVectorEq
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_0e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CartanExponentsNonnegMinusculeTopProduct
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_7f.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SphericalVectorMemFixedRight
import Theorems.hex_6a.hex_e1.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Meas_sum
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open Formalism.UG (Tj Ov qV IsUnifV Hecke IsBiInv conv dosetInd IsCommensurated GLint hAct AMF)
open GlobalTheory.LFun (KGL heckeVec IsSatVecGL satEig seg)
open GlobalTheory.PRep (fixed rightReg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ipf GlobalTheory.CompanionTheory.Ipf.Val GlobalTheory.CompanionTheory.Ipf.Val.SphM
open GlobalTheory.Hk3.MinuscTopLocal (dU)
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
variable {v}

theorem GlobalTheory.CompanionTheory.Ipf.Val.SphM.Eig.sum {n : ℕ} {B : Multiset ℂˣ} {ι : Type} (s : Finset ι) (f : ι → GL (Fin n) (Cv v) → ℂ) (μ : ι → ℂ)
    (h : ∀ i ∈ s, Eig v B (f i) (μ i)) (m : ∀ i ∈ s, f i ∈ Hecke ℂ (KGL v n)) :
    Eig v B (∑ i ∈ s, f i) (∑ i ∈ s, μ i) := by sorry
