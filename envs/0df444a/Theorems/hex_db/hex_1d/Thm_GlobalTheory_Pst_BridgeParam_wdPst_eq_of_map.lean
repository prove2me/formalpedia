-- Prove2me | Theorems.hex_db.hex_1d.Thm_GlobalTheory_Pst_BridgeParam_wdPst_eq_of_map
-- name    : GlobalTheory.Pst.BridgeParam.wdPst_eq_of_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:36:23.680269+00:00
-- url     : https://prove2.me/theorems/db1dff9f-b16e-555f-926b-a9a037daa050
-- title:
--   Bridge Param: wd Pst eq of map
-- statement:
--   The Bridge Param construction uses the wd Pst eq of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilDeligneParamAboveLIndependentLocalEmbedding.lean#L251-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilDeligneParamAboveLIndependentLocalEmbedding.lean#L251-L292

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.BridgeParam
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O O' : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [CommRing O'] [Algebra ℤ_[l] O'] [TopologicalSpace O']
  (B : LocBridge l E Ω (Dec (F := E) A) O) (B' : LocBridge l E Ω (Dec (F := E) A) O')
  (h : IsPlaceOver A w) (hj : Induces B) (hj' : Induces B')

theorem GlobalTheory.Pst.BridgeParam.wdPst_eq_of_map {L₁ L₂ : FinExt l}
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module ↥L₁.1 V₁] [Module ℚ_[l] V₁] [IsScalarTower ℚ_[l] ↥L₁.1 V₁]
    [AddCommGroup V₂] [Module ↥L₂.1 V₂] [Module ℚ_[l] V₂] [IsScalarTower ℚ_[l] ↥L₂.1 V₂]
    [FiniteDimensional ↥L₁.1 V₁] [FiniteDimensional ↥L₂.1 V₂]
    {ρ₁ : Representation ↥L₁.1 ↥(GK B.Kw) V₁} {ρ₂ : Representation ↥L₂.1 ↥(GK B'.Kw) V₂}
    [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ₁)] [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ₂)]
    (hV₁ : IsPst P ρ₁) (hV₂ : IsPst P ρ₂) (hdim : finrank ↥L₁.1 V₁ = finrank ↥L₂.1 V₂)
    (s : ↥L₁.1 →+* ↥L₂.1) (hs : ∀ a, (s a : Om l) = (a : Om l))
    (T : ↥(Dpst P ρ₁) →+ ↥(Dpst P ρ₂)) (hT : ∀ (a : ↥L₁.1) x, T (a • x) = s a • T x)
    (hm : ∀ c x, T (mulD P ρ₁ c x) = mulD P ρ₂ c (T x))
    (hw : ∀ σ x, T (weilD B h P ρ₁ σ x) = weilD B' h P ρ₂ σ (T x))
    (a : ↥L₂.1) (ha : a ≠ 0) (hN : ∀ x, T (monD P ρ₁ x) = a • monD P ρ₂ (T x))
    (hsp : ∀ y, wdMk P ι ρ₂ y ∈ Submodule.span ℂ (Set.range fun x => wdMk P ι ρ₂ (T x))) :
    wdPst P ι B h hj ρ₁ = wdPst P ι B' h hj' ρ₂ := by sorry
