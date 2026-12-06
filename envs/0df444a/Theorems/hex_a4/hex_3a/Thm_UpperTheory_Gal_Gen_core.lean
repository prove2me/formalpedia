-- Prove2me | Theorems.hex_a4.hex_3a.Thm_UpperTheory_Gal_Gen_core
-- name    : UpperTheory.Gal.Gen.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:46:35.300299+00:00
-- url     : https://prove2.me/theorems/a43ac38d-a57b-5a40-ba25-a4589cbecd6a
-- title:
--   Gen: core
-- statement:
--   The Gen construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/OpOfSmul.lean#L21-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/OpOfSmul.lean#L21-L52

import Definitions.hex_d6.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_BlockBoundAlt
import Definitions.hex_ef.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicFormWeightLevelSmoothAtPlaceStatement
import Definitions.hex_a5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_OpOfSmul
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Gen
open GlobalTheory.CongW (IntMat wtSize HasTypeVec IsIntegralOpW)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}

theorem UpperTheory.Gal.Gen.core (hT : ToPolyX) (hC : Combine) (hR : Restrict) {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (w₀ : HeightOneSpectrum (𝓞 E)) (K : Subgroup (UA E a)) (hK : K ≤ finU E a) (lam : (E →+* ℂ) → DomWeight a)
    (S : Type) [Fintype S] (Gn : S → Submodule ℂ (UA E a → ℂ) → Prop) (P : Submodule ℂ (UA E a → ℂ) → Prop)
    (hG : Dense ι (Wt.ofFam lam) K fun U => ∀ w, Gn w U) (hP : Dense ι (Wt.ofFam lam) K P)
    (J : Type) (t : J → (UA E a →₀ ℂ)) (η : Submodule ℂ (UA E a → ℂ) → J → ℂ) (hact : ActsBy K t η)
    (f : S → (UA E a →₀ ℂ)) (e : S → Submodule ℂ (UA E a → ℂ) → ℂ)
    (hf : ∀ w U, IsAutRepU U → (∀ φ ∈ U, (∀ x ∈ K, RU E a x φ = φ) → opOf (RU E a) (f w) φ = e w U • φ) ∧
        ((∃ φ ∈ U, φ ≠ 0 ∧ ∀ x ∈ K, RU E a x φ = φ) → (e w U ≠ 0 ↔ Gn w U)))
    (hF : FramedX ι (Wt.ofFam lam) (Sum.elim t f)) (U : Submodule ℂ (UA E a → ℂ)) (hU : OfType lam K U) :
    PolyApprox (fun j => ι.symm (η U j))
      {θ | ∃ U', OfType lam K U' ∧ P U' ∧ (∀ w, Gn w U') ∧ θ = fun j => ι.symm (η U' j)} := by sorry
