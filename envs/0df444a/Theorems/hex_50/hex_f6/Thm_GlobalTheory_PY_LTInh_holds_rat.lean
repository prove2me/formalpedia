-- Prove2me | Theorems.hex_50.hex_f6.Thm_GlobalTheory_PY_LTInh_holds_rat
-- name    : GlobalTheory.PY.LTInh.holds_rat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:46.229489+00:00
-- url     : https://prove2.me/theorems/50f645bf-e30e-56ed-a047-536f9870a06a
-- title:
--   LTInh: holds rat
-- statement:
--   The LTInh construction uses the holds rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/WeilDeligneCrystalline/ExistsNotInduces.lean#L350-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/WeilDeligneCrystalline/ExistsNotInduces.lean#L350-L430

import Mathlib
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_LTCrys
import Definitions.hex_d0.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ConradLocalTied
import Definitions.hex_03.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLubinTateChar
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinExistsHolds
import Definitions.hex_1b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlobalArtinReciprocityHolds
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_dd.hex_7c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ConclusionFinite_37c661364ca0e793
import Definitions.hex_83.hex_f7.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_CrystallineUnitParts_FinExtIsClosed
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne TensorProduct CompanionTheory.PRW.ACWD
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.PY GlobalTheory.PY.LTInh
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 ℚ)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]

theorem GlobalTheory.PY.LTInh.holds_rat (P : LocPrime l) (AI : LocAinf l P) (hT : Nonempty (LocTied l P AI)) (h : IsPlaceOver A w)
    (Bw : LocBridge l ℚ Ω (Dec (F := ℚ) A) O) (hB : GlobalTheory.Pst.Induces Bw) (a : Weil h →* (w.adicCompletion ℚ)ˣ)
    (ha : IsLocalArtin h a) (π : (w.adicCompletion ℚ)ˣ) (hπl : (π : w.adicCompletion ℚ) = l)
    (j₀ : {j : w.adicCompletion ℚ →+* Qbar l // Continuous j}) (LL : FinExt l)
    (ψ : ↥(Dec (F := ℚ) A) →* GL (Fin 1) ↥LL.1) (hc : Continuous (ent ψ))
    (hψ : ∀ σ : Weil h, ent ψ ⟨σ, Weil_le_Dec h σ.2⟩ =
      j₀.1 (((a σ : (w.adicCompletion ℚ)ˣ) : w.adicCompletion ℚ) * ((π : w.adicCompletion ℚ) ^ deg σ))) :
    Bw.IsCrysE P LL ψ ∧
      (∀ x ∈ Dcris (P.PD Bw.Kw) (Bw.repE LL ψ), ∃ c : ↥LL.1, (c : Qbar l) = (j₀.1 (π : w.adicCompletion ℚ))⁻¹ ∧
            (phiVB P (LL := ↥LL.1) ^ GlobalTheory.Pst.resDeg l w) x = c • x) ∧
      (∀ (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL.1), (∀ x : ℚ, j₀.1 (algebraMap ℚ (w.adicCompletion ℚ) x) =
          ((τ' ⟨Bw.j (algebraMap ℚ Ω x), Bw.j_E x⟩ : ↥LL.1) : Qbar l)) →
        ∀ n : ℤ, Bw.multE P LL ψ τ' n = if n = -1 then 1 else 0) ∧
      ∀ (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL.1), ¬ (∀ x : ℚ, j₀.1 (algebraMap ℚ (w.adicCompletion ℚ) x) =
          ((τ' ⟨Bw.j (algebraMap ℚ Ω x), Bw.j_E x⟩ : ↥LL.1) : Qbar l)) →
        ∀ n : ℤ, Bw.multE P LL ψ τ' n = if n = 0 then 1 else 0 := by sorry
