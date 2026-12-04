-- Prove2me | Theorems.hex_b5.hex_c3.Thm_GlobalTheory_KerT_RatLaw_inf_eq
-- name    : GlobalTheory.KerT.RatLaw.inf_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:20:22.62577+00:00
-- url     : https://prove2.me/theorems/b5c3ba2c-86fe-5ad4-8ce8-0fe23da1e474
-- title:
--   Rat Law: inf eq
-- statement:
--   The Rat Law construction uses the inf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ThetaStepDistributionEquivariantRational.lean#L381-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ThetaStepDistributionEquivariantRational.lean#L381-L396

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetIdLatGmap
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_fa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdDetConjFinite
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetStepEqZeroExample
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmoothStatement
import Definitions.hex_32.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetCCompSubstStatement
import Definitions.hex_04.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeCharProductFormulaNormOneStatement
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TameCharacterValuesEqHeckeCharLocalValuesStatement
import Definitions.hex_49.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCharEqHeckeCharLocalComponentOfValuesStatement
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRational
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_ec.hex_a9.Thm_GlobalTheory_ThetaMove_Full_inf
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.RatLaw
open Formalism.L2.Host (HChar ordF)
open GlobalTheory.CharVal (valuation_conjP)
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {σ₀ : X.K →+* ℂ} {e : Fin R.m → X.Tau → ℚ} {m0 : Fin R.m → HChar X.E} {eta ξ : HChar X.E}

theorem GlobalTheory.KerT.RatLaw.inf_eq (hX : X.Ok) {χ : HChar X.E} {ez : X.Tau → ℤ} (h : χ.HasInfQ (X.embC σ₀) fun τ => -(ez τ : ℚ)) {x : X.Eˣ} {z : X.E}
    (hx : (x : X.E) = z * star (x : X.E)) : ((χ.inf x : ℂˣ) : ℂ) = σ₀ (∏ τ, X.emb τ z ^ (-ez τ)) := by sorry
