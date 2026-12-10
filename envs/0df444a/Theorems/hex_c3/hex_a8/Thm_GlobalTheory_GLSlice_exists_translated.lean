-- Prove2me | Theorems.hex_c3.hex_a8.Thm_GlobalTheory_GLSlice_exists_translated
-- name    : GlobalTheory.GLSlice.exists_translated
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:39:31.019327+00:00
-- url     : https://prove2.me/theorems/c3a8de22-73a3-597b-b448-c59a142774a5
-- title:
--   GLSlice: exists translated
-- statement:
--   The GLSlice construction uses the exists translated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalFormsGlOfOpenLevel.lean#L202-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalFormsGlOfOpenLevel.lean#L202-L264

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
import Definitions.hex_50.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainMeasureFinite
import Definitions.hex_d3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFundamentalDomainUnipotent
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalSpaceAutomorphicSmoothing
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_2f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegralStatement
import Definitions.hex_63.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIntegralLeftInvariantStatement
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowthStatement
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraCapelliUniformDiagonalBlocksStatement
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSlowlyIncreasingKilledCapelliPoStatement
import Definitions.hex_d3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsGlOfOpenLevel
import Theorems.hex_a7.hex_8e.Thm_GlobalTheory_Grow_UnifModGrowth_growth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.LeviGA GlobalTheory.AutGrowth Polynomial
open Formalism.REAL (qdet)
open GlobalTheory GlobalTheory.GLSlice
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b : ℕ}

theorem GlobalTheory.GLSlice.exists_translated {L : Subgroup (GL (Fin a) (Af E))} (hL : IsOpen (L : Set (GL (Fin a) (Af E))))
    {W : Submodule ℂ (Kinf E a → ℂ)} (hW : FiniteDimensional ℂ W) {X : Set (Module.End ℂ (Sm E a) → ℂ)} (hX : X.Finite)
    (N : ℕ) {r : ℕ} (hr : r ≤ a) [MeasurableSpace (BlockIx a r → Ad E)] [BorelSpace (BlockIx a r → Ad E)]
    {μ : Measure (BlockIx a r → Ad E)} {𝓕 : Set (BlockIx a r → Ad E)} (hμ : μ.IsAddHaarMeasure)
    (h𝓕 : IsAddFundamentalDomain (ratN E a r) 𝓕 μ) (h1 : μ 𝓕 = 1) (t : GL (Fin a) (Af E)) (κ : Kinf E a) :
    ∃ (L' : Subgroup (GL (Fin a) (Af E))) (W' : Submodule ℂ (Kinf E a → ℂ)) (q : (E →+* ℂ) → ℂ → ℂ[X]),
      IsOpen (L' : Set (GL (Fin a) (Af E))) ∧ FiniteDimensional ℂ W' ∧ (∀ τ u, q τ u ≠ 0) ∧
      ∀ φ ∈ Submodule.span ℂ (GlobalTheory.HCF.formsGL E a L W X N), ∃ ψ : Sm E a,
        (∀ g, ψ.1 g = ∫ x in 𝓕, φ.1 (unip x * (g * finGL E a t * infGL E a (Unitary.toUnits κ))) ∂μ) ∧
        (∀ γ g, ψ.1 (ratGL E a (blkGL hr γ) * g) = ψ.1 g) ∧ (∀ k ∈ L', finRep E a k ψ = ψ) ∧
        (∀ g, (fun k : Kinf E a => (cptRep E a k ψ).1 g) ∈ W') ∧ ψ.1 ∈ growth E a ∧ ∀ τ u p,
        (aeval (qdet (fun i j : Fin r => Eop (a := a) τ (fstIx hr i) (fstIx hr j)) u) (q τ u) ψ).1 (blkGL hr p) = 0 ∧
        (aeval (qdet (fun i j : Fin (a - r) => Eop (a := a) τ (sndIx hr i) (sndIx hr j)) u) (q τ u) ψ).1
          (blkGL hr p) = 0 := by sorry
