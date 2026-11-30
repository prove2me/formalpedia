-- Prove2me | Theorems.hex_4d.hex_ea.Thm_GlobalTheory_LocalConditionCount_card_local
-- name    : GlobalTheory.LocalConditionCount.card_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:34:25.515922+00:00
-- url     : https://prove2.me/theorems/4deae6e1-9d74-576a-8c2b-442d3f4826fc
-- title:
--   Local Condition Count: card local
-- statement:
--   The Local Condition Count construction uses the card local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCountOfSetup.lean#L195-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCountOfSetup.lean#L195-L314

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteContinuousCocyclesLocalGaloisRep
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalGaloisRepInvariantsFromFractionRing
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_82.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisEmbeddingCount
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralNormLe
import Definitions.hex_ac.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountOfSetup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.LocalConditionCount
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O)
set_option maxHeartbeats 1600000

theorem GlobalTheory.LocalConditionCount.card_local [IsDiscreteValuationRing O] [IsTopologicalRing O] (hO : IsAdic (IsLocalRing.maximalIdeal O))
    (hfin : Formalism.GaloisCohomology.LocalFinitenessK) (P : LocPrime l) {m : ℕ} (T : ↥Gw →* GL (Fin m) O)
    (hT : Continuous fun g => ((T g : GL (Fin m) O) : Matrix (Fin m) (Fin m) O))
    (h0 : Formalism.WeaklyAdmissibleFiltrations.H0V (Bw.rep T) = ⊥) {Λ K : Type} [CommRing Λ] [Algebra O Λ] [AddCommGroup K] [Module Λ K] [Finite K]
    [TopologicalSpace K] [DiscreteTopology K]
    (hK : ∀ a ∈ IsLocalRing.maximalIdeal O, ∀ b : K, algebraMap O Λ a • b = 0)
    (ρ : Representation Λ ↥Gw (Fin m → K))
    (hρ : ∀ g x a, ρ g x a = ∑ b, algebraMap O Λ ((T g : Matrix (Fin m) (Fin m) O) a b) • x b) :
    Nat.card (Submodule.span Λ {x : H1 ρ | ∃ (z : Z1 ρ) (c : ↥(GK Bw.Kw) → Fin m → ↥Bw.LL.1) (y : ↥Gw → Fin m → O) (b : K),
      c ∈ Formalism.WeaklyAdmissibleFiltrations.finiteCocycles (P.PD Bw.Kw) (Bw.rep T) ∧ (∀ g a, c (Bw.e g) a = Bw.toLL (y g a)) ∧
      (∀ g a, (z : ↥Gw → Fin m → K) g a = algebraMap O Λ (y g a) • b) ∧ x = Submodule.Quotient.mk z}) =
    Nat.card (H0 ρ) * Nat.card K ^ Module.finrank ↥Bw.LL.1 (Formalism.WeaklyAdmissibleFiltrations.FiniteCohomology (P.PD Bw.Kw) (Bw.rep T)) := by sorry
