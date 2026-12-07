-- Prove2me | Theorems.hex_67.hex_7b.Thm_GlobalTheory_MixCompare_exists_mixed
-- name    : GlobalTheory.MixCompare.exists_mixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:31.323075+00:00
-- url     : https://prove2.me/theorems/677b2492-fe52-57f2-b59e-714d048c7e8f
-- title:
--   Mix Compare: exists mixed
-- statement:
--   The Mix Compare construction uses the exists mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTripleRealizationSquareClass.lean#L117-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTripleRealizationSquareClass.lean#L117-L162

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_e4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlipAtEq
import Definitions.hex_e9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNatDatumSquareFlip
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
import Definitions.hex_c8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNegConjMemberHermitianLatticeSpaceData
import Definitions.hex_19.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomSuppSplit
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSymplecticSelfZeroSplitSupported
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_7f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSmulOfCommuteHeisenbergLinearModelSchwartzBruhStatement
import Definitions.hex_5d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalityTensorModelVWStatement
import Definitions.hex_b1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPartialFourierColumnBlockSchwartzBruhatStatement
import Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialFourierSumInverseOfLatticeDepth
import Definitions.hex_97.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorSymplecticFormAtSplitFinitePlaceStatement
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorIsotropicTranslationCharSplitStatement
import Definitions.hex_a3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceIsoReadingComponentsCharactersStatement
import Definitions.hex_c4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMixedLagrangianChartIntegralRowChangeStatement
import Definitions.hex_56.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleRealizationSquareClass
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA skewGram blkU conjU UB)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple UAt ratU mat Acts SInf At piW psiLoc)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.MixCompare
open GlobalTheory.FlipMatch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {Y : Spc F E d} {M : Model σ X Y} {ψ : AddChar (AF F) ℂ} {v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F}

theorem GlobalTheory.MixCompare.exists_mixed {k R C : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] {ψ₀ : AddChar k Circle} {ϖ : kˣ} (hϖ : IsUnif ϖ)
    (hψ : HasConductor ψ₀ 1) {j : Fv F v ≃+* k} (hj : IsLocIso j) {κ : k} (hκ : κ ≠ 0) {χ : Fv F v → ℂ}
    (hχ : ∀ x, χ x = ψ₀ (κ * j x)) {eA : Fin n ≃ R} {eC : Fin d ≃ C} {g h} {P : Finset C} {A A' co}
    {a b : Matrix (Fin n) (Fin d) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E) → Matrix (Fin n) (Fin d) (Fv F v)}
    (hc : IsMixChart v A A' co (fun u => chart j eA eC g h (a u)) (fun u => κ • chart j eA eC (invT g) (invT h) (b u)) P)
    {ι₀ : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin d) (Fv F v) → ℂ)}
    (hb : Set.BijOn ι₀ (GlobalTheory.WeilM.SB (Fin n × Fin d → Fv F v) : Set _) (GlobalTheory.WeilM.SB (Matrix (Fin n) (Fin d) (Fv F v)) : Set _))
    (ha : ∀ u, At (evFin F v) u → pairM (a u) (b u) = 0 → ∀ φ ∈ GlobalTheory.WeilM.SB _, ∀ φ₁ ∈ GlobalTheory.WeilM.SB _,
      Acts (evFin F v) (M.co.rho ψ u) φ φ₁ → ∀ Z, ι₀ φ₁ Z = χ (pairM Z (b u)) * ι₀ φ (Z + a u))
    (hs : ∀ x u, At (evFin F v) x → At (evFin F v) u →
      ψ (GlobalTheory.WeilM.symp (R := AF F) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA σ) (-1) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.incM F X.J) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.incM F Y.J) x u) =
        χ (pairM (a x) (b u) - pairM (b x) (a u))) :
    ∃ ι, IsLagrModel M ψ v A A' co ι ∧ ∀ φ ∈ GlobalTheory.WeilM.SB _, ∀ m, IsNatDatum ϖ m (ι φ) →
      ι₀ φ = fun Z => fourierSum ψ₀⁻¹ ϖ m P (ι φ) (chart j eA eC g h Z) := by sorry
