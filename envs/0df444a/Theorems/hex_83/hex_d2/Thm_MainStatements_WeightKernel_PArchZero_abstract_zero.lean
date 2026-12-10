-- Prove2me | Theorems.hex_83.hex_d2.Thm_MainStatements_WeightKernel_PArchZero_abstract_zero
-- name    : MainStatements.WeightKernel.PArchZero.abstract_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T10:16:20.57337+00:00
-- url     : https://prove2.me/theorems/83d27372-f928-53e5-9397-99fd1dcf0302
-- title:
--   PArch Zero: abstract zero
-- statement:
--   The PArch Zero construction uses the abstract zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PArchZero.lean#L24-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PArchZero.lean#L24-L65

import Definitions.hex_43.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ArchUnimod
import Definitions.hex_67.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicTermsVanish
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_0b.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PArchZero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData NoFixed)
open GlobalTheory.TrMult GlobalTheory.TruncKer
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PArchZero
variable {D : D7} {V : HSp D}

theorem MainStatements.WeightKernel.PArchZero.abstract_zero (hB : BumpOn) (hV : Vanish) (hFD : FDRight)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) [SFinite μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) {γ : G} (hγ : γ ∈ Γ)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {n : ℕ} (ι : H →* Matrix (Fin n) (Fin n) ℂ)
    (hι : Topology.IsClosedEmbedding (matCoord ι)) (π : G →* H) (hπ : Continuous π) (e : H →* G)
    (he : ∀ k, π (e k) = k) (R : G → ℂ) (hRc : Continuous R) (hRe : ∀ k g, R (e k * g * e k⁻¹) = R g)
    (hcs : ∀ φ ∈ CcMat ι, HasCompactSupport fun g => R g * φ (π g))
    (hint : ∀ φ ∈ CcMat ι, IntegrableOn (GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.classKernel Γ γ fun g => R g * φ (π g)) 𝓕 μ)
    (B : Mx n × Mx n → ℝ) (hw : IsWeight ι (π γ) B) (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (dt : Measure (cent (π γ))) [dt.IsHaarMeasure] [dt.IsMulRightInvariant] (φ : H → ℂ) (hφ : φ ∈ CcMat ι)
    (h0 : HasOrbInt ν (π γ) dt φ 0) :
    ∫ x in 𝓕, GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.classKernel Γ γ (fun g => R g * φ (π g)) x ∂μ = 0 := by sorry
