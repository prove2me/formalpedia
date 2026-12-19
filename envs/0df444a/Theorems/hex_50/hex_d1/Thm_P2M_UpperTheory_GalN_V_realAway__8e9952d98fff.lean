-- Prove2me | Theorems.hex_50.hex_d1.Thm_P2M_UpperTheory_GalN_V_realAway__8e9952d98fff
-- name    : P2M_UpperTheory_GalN_V_realAway__8e9952d98fff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T15:51:24.335199+00:00
-- url     : https://prove2.me/theorems/50d1f947-432f-5eab-93e8-d1a5b0552d37
-- title:
--   P2 M Upper Theory Gal N V real Away  8e9952d98fff: P2 M Upper Theory Gal N V real Away  8e9952d98fff
-- statement:
--   The P2 M Upper Theory Gal N V real Away  8e9952d98fff construction uses the P2 M Upper Theory Gal N V real Away  8e9952d98fff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/RealAway.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/RealAway.lean#L45-L51

import Definitions.hex_84.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharPolCharCongr
import Definitions.hex_48.hex_04.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_RealOld
import Definitions.hex_f1.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SatFrob
import Definitions.hex_8c.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_RealAway
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w} {l : ℕ} [Fact l.Prime] {n : ℕ}
  {ι : Qbar l ≃+* ℂ} {r : G E Ω →* GL (Fin n) (Qbar l)} {y : WD h}

theorem P2M_UpperTheory_GalN_V_realAway__8e9952d98fff (H : ExRN) (F Ω : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (n : ℕ) [Fact (n = 2)] (hn : 1 ≤ n) (π : TR.CuspSub F n) (χ : HChar F)
    (hreg : π.IsRegAlg) (hpol : π.Polarized χ) (r : G F Ω →* GL (Fin n) (Qbar l)) (hr : Continuous r) (hatt : AttR ι r π)
    (v : HeightOneSpectrum (𝓞 F)) (hv : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal) (A : ValuationSubring Ω) (h : IsPlaceOver A v)
    (rc : IrrGL (v.adicCompletion F) → WD h) (hrc : IsRec h rc) (σ) (hσ : π.IsLocComp v σ) : WDN ι r (rc (algNorm σ)) := by sorry

alias «UpperTheory».«GalN».«V».«realAway'» := P2M_UpperTheory_GalN_V_realAway__8e9952d98fff
