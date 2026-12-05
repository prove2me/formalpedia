-- Prove2me | Theorems.hex_a2.hex_62.Thm_GlobalTheory_CompanionTheory_RgHeA_CoefHS_isHilbertSchmidt_coefOp
-- name    : GlobalTheory.CompanionTheory.RgHeA.CoefHS.isHilbertSchmidt_coefOp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:18:37.098821+00:00
-- url     : https://prove2.me/theorems/a26287d4-ef97-5ea4-b2c3-2666e896b109
-- title:
--   Coef HS: is Hilbert Schmidt coef Op
-- statement:
--   The Coef HS construction uses the is Hilbert Schmidt coef Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalDegreeMatrixCoefficientNorm.lean#L63-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalDegreeMatrixCoefficientNorm.lean#L63-L92

import Mathlib
import Definitions.hex_ee.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulInner
import Definitions.hex_2c.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalDegreeMatrixCoefficientNorm
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods GlobalTheory.CompanionTheory.RgHeA
open scoped InnerProductSpace ComplexConjugate ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeA GlobalTheory.CompanionTheory.RgHeA.CoefHS

theorem GlobalTheory.CompanionTheory.RgHeA.CoefHS.isHilbertSchmidt_coefOp : ∀ {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
    [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ν : Measure Γ) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup B]
    [InnerProductSpace ℂ B] [CompleteSpace B] (σ : Γ → (A →L[ℂ] A)) (ρ : Γ → (B →L[ℂ] B)) (d : ℝ) (hσ : IsU σ), IsU ρ → IsFd ν σ d →
    ∀ (v : B) (hm : Integrable (fun g => star ⟪v, ρ g v⟫_ℂ) ν),
    GroundTheory.Automorphic.IsHilbertSchmidt (coefOp ν σ hσ (fun g => star ⟪v, ρ g v⟫_ℂ) hm) := by sorry
