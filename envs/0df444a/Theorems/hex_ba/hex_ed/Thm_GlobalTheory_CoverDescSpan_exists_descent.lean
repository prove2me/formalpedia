-- Prove2me | Theorems.hex_ba.hex_ed.Thm_GlobalTheory_CoverDescSpan_exists_descent
-- name    : GlobalTheory.CoverDescSpan.exists_descent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:14:13.909659+00:00
-- url     : https://prove2.me/theorems/baedda2c-65a2-588d-9548-fd0ac2831442
-- title:
--   Cover Desc Span: exists descent
-- statement:
--   The Cover Desc Span construction uses the exists descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoverFormLevelInvariantMemSpanBaseForms.lean#L417-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoverFormLevelInvariantMemSpanBaseForms.lean#L417-L448

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_01.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecMemIdealLatHat
import Definitions.hex_fd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationLiftEqLevelMoveUnitConst
import Definitions.hex_60.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedSectionReadingEqMovedFrameReading
import Definitions.hex_21.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemCuspFormsOfMultipleRationalIsometryMove
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_36.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseCoverFramesDifferByRationalIsometry
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoverDictionaryAdelicElementComponent
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Counterexamples_ThetaValuation_CongruenceSpanLevel
import Definitions.hex_3e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverFormLevelInvariantMemSpanBaseForms
import Theorems.hex_d8.hex_31.Thm_GlobalTheory_CompIdem_exists_descent
import Theorems.hex_8c.hex_62.Thm_GlobalTheory_DegKer_exists_descent
import Theorems.hex_00.hex_31.Thm_GlobalTheory_DescTheta_exists_descent
import Theorems.hex_e1.hex_19.Thm_GlobalTheory_HomDerivDescent_exists_descent
import Theorems.hex_0c.hex_f8.Thm_GlobalTheory_KeyGalDesc_exists_descent
import Theorems.hex_ba.hex_2d.Thm_GlobalTheory_LevelExpansion_exists_descent
import Theorems.hex_50.hex_fa.Thm_GlobalTheory_LinDescent_exists_descent
import Theorems.hex_2d.hex_5b.Thm_GlobalTheory_PointDescent_exists_descent
import Theorems.hex_6f.hex_d4.Thm_GlobalTheory_SpecialTorsion_exists_descent
import Theorems.hex_b4.hex_b2.Thm_GlobalTheory_UT_PullDescent_exists_descent
import Theorems.hex_36.hex_bb.Thm_GlobalTheory_UU_PackageDescent_exists_descent
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverDescSpan
open NumberField IsDedekindDomain CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open GlobalTheory.DictMove (Carries)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
set_option maxHeartbeats 1000000

theorem GlobalTheory.CoverDescSpan.exists_descent : ∀ (D : D7) (T : CoreJ D), LawsJ T → ∀ j, Formalism.L2.Pj.InR D j → ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ → ∀ C : Cover T j σ, C.IsUnif → ∀ (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ), Dom a n → (∀ k ∈ T.Kf j σ, ∀ h, T.mu j σ (h * k) = T.mu j σ h) → ∀ Φ₂ ∈ Formalism.L2.Pj.holSub0 C.U₂.X (laU C.U₂ a n), Φ₂ ∈ Submodule.span ℂ (rdU C.U₂ '' (sec C.d.Xo₂ C.d.c₂ a n : Set (Rul C.d.Xo₂ C.d.c₂))) → (∀ k ∈ T.Kf j σ, ∀ h, adel (T.V j σ) C.dict₂ (muPin (T.V j σ) C.dict₂ (T.mu j σ) C.cc₂) Φ₂ (h * k) = adel (T.V j σ) C.dict₂ (muPin (T.V j σ) C.dict₂ (T.mu j σ) C.cc₂) Φ₂ h) → ∃ Φ ∈ Formalism.L2.Pj.holSub0 (T.U j σ).X (laU (T.U j σ) a n), adel (T.V j σ) C.dict₂ (muPin (T.V j σ) C.dict₂ (T.mu j σ) C.cc₂) Φ₂ = adel (T.V j σ) (T.dict j σ) (muPin (T.V j σ) (T.dict j σ) (T.mu j σ) (T.cE j σ)) Φ := by sorry
