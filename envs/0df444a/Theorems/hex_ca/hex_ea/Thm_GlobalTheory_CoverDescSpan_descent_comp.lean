-- Prove2me | Theorems.hex_ca.hex_ea.Thm_GlobalTheory_CoverDescSpan_descent_comp
-- name    : GlobalTheory.CoverDescSpan.descent_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:10:56.95768+00:00
-- url     : https://prove2.me/theorems/caeaf3f0-0358-59f8-829f-20fb15ea3c93
-- title:
--   Cover Desc Span: descent comp
-- statement:
--   The Cover Desc Span construction uses the descent comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoverFormLevelInvariantMemSpanBaseForms.lean#L320-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoverFormLevelInvariantMemSpanBaseForms.lean#L320-L409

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
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.FinalJoin
variable {T : CoreJ D} {j : ℕ} {σ : T.Q.c.F →+* ℂ}
  {θ : (D.host.E →+* ℂ) → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
set_option maxHeartbeats 1000000

theorem GlobalTheory.CoverDescSpan.descent_comp (hT : LawsJ T) (hj : InR D j) (hσ : GoodEmb T.Q.c σ) (hr : (T.V j σ).rank = D.R.r)
    (hθ : ∀ τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ (θ τ)) (C : Cover T j σ) (hC : C.IsUnif)
    {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hDom : Dom a n) (Φ₂ : FDSec C.U₂.X)
    (hSS : ∀ k, Φ₂ k ∈ (C.U₂.X k).SS (laU C.U₂ a n k))
    (hinv : ∀ h δ u, δ ∈ GQ (T.V j σ) → u ∈ GinfC (T.V j σ) →
      Φ₂ (C.dict₂ (δ * h * u)).1 (C.dict₂ (δ * h * u)).2 =
        Φ₂ (C.dict₂ h).1 (rmul (C.dict₂ h).2 (realFr (T.V j σ) hr θ (T.x₀ j σ) u _)))
    (hK : ∀ κ ∈ T.Kf j σ, ∀ h, C.cc₂ (C.dict₂ (h * κ)).1 * Φ₂ (C.dict₂ (h * κ)).1 (C.dict₂ (h * κ)).2 =
      C.cc₂ (C.dict₂ h).1 * Φ₂ (C.dict₂ h).1 (C.dict₂ h).2) (k : (T.U j σ).Comp) :
    ∃ P ∈ ((T.U j σ).X k).SS (laU (T.U j σ) a n k), (∀ x, x ∉ ((T.U j σ).X k).dom → P x = 0) ∧
      ∀ h x, T.dict j σ h = ⟨k, x⟩ → P x = C.cc₂ (C.dict₂ h).1 * Φ₂ (C.dict₂ h).1 (C.dict₂ h).2 := by sorry
