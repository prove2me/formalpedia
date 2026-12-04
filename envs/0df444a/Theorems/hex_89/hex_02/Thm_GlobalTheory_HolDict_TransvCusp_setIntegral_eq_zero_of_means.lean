-- Prove2me | Theorems.hex_89.hex_02.Thm_GlobalTheory_HolDict_TransvCusp_setIntegral_eq_zero_of_means
-- name    : GlobalTheory.HolDict.TransvCusp.setIntegral_eq_zero_of_means
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:23:51.71687+00:00
-- url     : https://prove2.me/theorems/890291e4-3de5-5d5c-a9b7-b854f2cb8919
-- title:
--   Transv Cusp: set Integral eq zero of means
-- statement:
--   The Transv Cusp construction uses the set Integral eq zero of means property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicCuspFormTransvectionConstantTermsZero.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicCuspFormTransvectionConstantTermsZero.lean#L21-L43

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_e0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAdelicFormOfBoundedSectionStatement
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
import Definitions.hex_6e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransvectionSubgroupCocompactHaarFundamentalDomaStatement
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCuspFormTransvectionConstantTermsZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TransvCusp

theorem GlobalTheory.HolDict.TransvCusp.setIntegral_eq_zero_of_means {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [MeasurableSpace Z]
    [BorelSpace Z] (hc : ∀ a b : Z, a * b = b * a) (Γ : Subgroup Z) [Countable Γ] (μ : Measure Z) [μ.IsMulLeftInvariant]
    (𝓕 : Set Z) (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (hfin : μ 𝓕 ≠ ⊤) {ι : Type} [Fintype ι] (F : Z → ℂ) (hF : Continuous F)
    (C : ℝ) (hb : ∀ z, ‖F z‖ ≤ C) (hΓ : ∀ γ ∈ Γ, ∀ z, F (γ * z) = F z) (u : (ι → ℝ) → Z) (hu : Continuous u)
    (B : Set (ι → ℝ)) (hB0 : 0 < volume B) (hB : volume B < ⊤) (h0 : ∀ z, ∫ s in B, F (u s * z) = 0) :
    ∫ z in 𝓕, F z ∂μ = 0 := by sorry
