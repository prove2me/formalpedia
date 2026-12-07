-- Prove2me | Theorems.hex_4e.hex_9a.Thm_GlobalTheory_SplitSvN_proportional_of_coeff
-- name    : GlobalTheory.SplitSvN.proportional_of_coeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T22:41:40.546732+00:00
-- url     : https://prove2.me/theorems/4e9afc41-cc98-55ac-b5bc-71761dd3c6df
-- title:
--   Split Sv N: proportional of coeff
-- statement:
--   The Split Sv N construction uses the proportional of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSeriesFactorizableRestrictionFinite.lean#L83-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSeriesFactorizableRestrictionFinite.lean#L83-L173

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_8f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RapidDecayAdelicIntegrablePeriodisationContinuou
import Definitions.hex_32.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyRealSelfAnnihilatorAdeleCharacter
import Definitions.hex_ef.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFourierEqZero
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesFactorizableRestrictionFinite
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.SplitSvN
open MeasureTheory Matrix ComplexConjugate

theorem GlobalTheory.SplitSvN.proportional_of_coeff {R : Type} [CommRing R] [Invertible (2 : R)] [TopologicalSpace R] [IsTopologicalRing R]
    [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R] {κ : Type} [Fintype κ]
    [MeasurableSpace (κ → R)] [BorelSpace (κ → R)] (ψ : AddChar R ℂ) (hψc : Continuous ψ) (hψn : ∀ x, ‖ψ x‖ = 1)
    (hψs : ∀ x, (∀ y, ψ (x * y) = 1) → x = 0) (e : R) (he : e * e = e) (a b v Φ Ψ : (κ → R) → ℂ)
    (hΦ : ∀ x, Φ x = a (e • x) * v (x - e • x)) (hΨ : ∀ x, Ψ x = b (e • x) * v (x - e • x))
    (cΦ : Continuous Φ) (cΨ : Continuous Ψ) (bΦ : ∃ C, ∀ x, ‖Φ x‖ ≤ C) (bΨ : ∃ C, ∀ x, ‖Ψ x‖ ≤ C)
    (iΦ : ∀ μ : Measure (κ → R), μ.IsAddHaarMeasure → Integrable Φ μ)
    (iΨ : ∀ μ : Measure (κ → R), μ.IsAddHaarMeasure → Integrable Ψ μ)
    (h : ∀ x₁ y₁ : κ → R, e • x₁ = x₁ → e • y₁ = y₁ → ∀ μ : Measure (κ → R), μ.IsAddHaarMeasure →
      ∫ x, Ψ x * conj (schr ψ (x₁, y₁) Ψ x) ∂μ = ∫ x, Φ x * conj (schr ψ (x₁, y₁) Φ x) ∂μ) :
    ∃ c : ℂ, Ψ = c • Φ := by sorry
