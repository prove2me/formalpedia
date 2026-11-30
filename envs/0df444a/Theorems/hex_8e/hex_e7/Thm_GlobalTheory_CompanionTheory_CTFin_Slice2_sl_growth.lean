-- Prove2me | Theorems.hex_8e.hex_e7.Thm_GlobalTheory_CompanionTheory_CTFin_Slice2_sl_growth
-- name    : GlobalTheory.CompanionTheory.CTFin.Slice2.sl_growth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:19:42.305606+00:00
-- url     : https://prove2.me/theorems/8ee7cd0d-8682-531a-9455-134eddc40d71
-- title:
--   Slice2: sl growth
-- statement:
--   The Slice2 construction uses the sl growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermAuxiliaryStatementB.lean#L348-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermAuxiliaryStatementB.lean#L348-L366

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice2
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem GlobalTheory.CompanionTheory.CTFin.Slice2.sl_growth (F : Sm E (r + s))
    (a5 : ∀ g : GA E (r + s), ∃ (C : ℝ) (N : ℕ), ∀ y, ‖F.1 (g * infGL E (r + s) y)‖ ≤ C * height y ^ N)
    (m₁ : GA E r) (t : GL (Fin (r + s)) (Af E)) (κ : Kinf E (r + s)) (g : GA E s) :
    ∃ (C : ℝ) (N : ℕ), ∀ y, ‖(sl F m₁ t κ).1 (g * infGL E s y)‖ ≤ C * height y ^ N := by sorry
