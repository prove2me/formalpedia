-- Prove2me | Theorems.hex_52.hex_29.Thm_GlobalTheory_HostBC_baseChange_speh
-- name    : GlobalTheory.HostBC.baseChange_speh
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:13:23.631106+00:00
-- url     : https://prove2.me/theorems/52298fdd-536d-5976-84c1-421273508dca
-- title:
--   Host BC: base Change speh
-- statement:
--   The Host BC construction uses the base Change speh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicRepIsobaricDecomposition.lean#L63-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicRepIsobaricDecomposition.lean#L63-L145

import Mathlib
import Definitions.hex_3f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeDefinite
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_f8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehShapeIffOfDiscreteSpectrum
import Definitions.hex_cb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockValAe
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateSplitPlaceOffStableSet
import Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFamilyIffRationalHecke
import Definitions.hex_b6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicRepIsobaricDecomposition
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Mult Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HostBC
open GlobalTheory.DiscSpec GlobalTheory.DefiniteBC

theorem GlobalTheory.HostBC.baseChange_speh : GlobalTheory.Published.BaseChangeDefiniteUnitary → GlobalTheory.Published.DiscreteSpectrumGL →
    ∀ (D : D7) (n : ℕ),
    haveI := host_isCMField D.host
    ∀ U : Submodule ℂ (UA D.host.E n → ℂ), IsAutRepU U →
    ∃ (r : ℕ) (m d : Fin r → ℕ) (π : ∀ i, CuspSub D.host.E (m i)),
      (∀ i, 1 ≤ m i ∧ 1 ≤ d i ∧ (π i).IsCsd) ∧ ∑ i, m i * d i = n ∧
      (∀ (τ : D.host.E →+* ℂ) (lam : DomWeight n), HasWeightAt U τ lam → ∃ A A' : Fin r → Multiset ℂ,
        (∀ i, (π i).HasInfChar τ (A i) ∧ (π i).HasInfChar (ComplexEmbedding.conjugate τ) (A' i)) ∧
        ∑ i, GlobalTheory.SphGal.spehInf (d i) (A i) = infOfWeight lam ∧
        ∑ i, GlobalTheory.SphGal.spehInf (d i) (A' i) = (infOfWeight lam).map fun z => -z) ∧
      ∀ P : HeightOneSpectrum (𝓞 D.host.E), IsUnramU U P → ∃ B : Fin r → Multiset ℂˣ,
        (∀ i, GlobalTheory.LFun.HasSatGL P ((π i).locRep P) (B i)) ∧
        (Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) P.asIdeal ≠ P.asIdeal →
          ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X)
            (ρ : Representation ℂ (GL (Fin n) (P.adicCompletion D.host.E)) X),
            IsCompAlong U (locU n P) ((cLoc P).comp (locU n P).subtype) ρ ∧ ∃ Bs : Multiset ℂˣ, GlobalTheory.LFun.HasSatGL P ρ Bs ∧
              Bs.map (fun b : ℂˣ => (b : ℂ)) = ∑ i, GlobalTheory.SphGal.spehSat (Formalism.ConjugateSelfDual.normV P) (d i) (B i)) ∧
        (Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) P.asIdeal = P.asIdeal →
          ∀ (σ : P.adicCompletion D.host.E →+* P.adicCompletion D.host.E) (ϖ : P.adicCompletion D.host.E) (q : ℕ),
            IsConjAt P σ → IsUnramInv ϖ σ q → ∀ α : Fin (n / 2) → ℂˣ, HasSatAt U P σ ϖ q α →
              bcPar n (fun i => (α i : ℂ)) = ∑ i, GlobalTheory.SphGal.spehSat (Formalism.ConjugateSelfDual.normV P) (d i) (B i)) := by sorry
