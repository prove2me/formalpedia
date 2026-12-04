-- Prove2me | Theorems.hex_a5.hex_43.Thm_PositivityTheory_Pf1_CLGD_WdRestrict_wdRep_iso_of_equiv
-- name    : PositivityTheory.Pf1.CLGD.WdRestrict.wdRep_iso_of_equiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:42:16.133382+00:00
-- url     : https://prove2.me/theorems/a543e612-221b-51b8-a4df-2199c7f26343
-- title:
--   Wd Restrict: wd Rep iso of equiv
-- statement:
--   The Wd Restrict construction uses the wd Rep iso of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/WdRestrict.lean#L369-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/WdRestrict.lean#L369-L392

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_16.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_WdRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open scoped Pointwise Topology
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.WdRestrict
open GlobalTheory.Pst.EnlargeCoeff
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw)

theorem PositivityTheory.Pf1.CLGD.WdRestrict.wdRep_iso_of_equiv {L₁ L₂ : FinExt l}
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module ↥L₁.1 V₁] [Module ℚ_[l] V₁] [IsScalarTower ℚ_[l] ↥L₁.1 V₁]
    [AddCommGroup V₂] [Module ↥L₂.1 V₂] [Module ℚ_[l] V₂] [IsScalarTower ℚ_[l] ↥L₂.1 V₂]
    {ρ₁ : Representation ↥L₁.1 ↥(GK Bw.Kw) V₁} {ρ₂ : Representation ↥L₂.1 ↥(GK Bw.Kw) V₂}
    [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ₁)] [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ₂)]
    (e : WDSpace P ι ρ₁ ≃ₗ[ℂ] WDSpace P ι ρ₂)
    (hΦρ : ∀ σ y, e (wdRho P ι Bw h hj ρ₁ σ y) = wdRho P ι Bw h hj ρ₂ σ (e y))
    (hΦN : ∀ y, e (wdN P ι ρ₁ y) = wdN P ι ρ₂ (e y)) :
    (wdRep P ι Bw h hj ρ₁).Iso (wdRep P ι Bw h hj ρ₂) := by sorry
