-- Prove2me | Theorems.hex_a4.hex_ea.Thm_GlobalTheory_Dict_SubJet_exists_jet_of_periods
-- name    : GlobalTheory.Dict.SubJet.exists_jet_of_periods
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:11.869672+00:00
-- url     : https://prove2.me/theorems/a4ea7ef9-e5a4-56c1-a600-3781238dd3a9
-- title:
--   Sub Jet: exists jet of periods
-- statement:
--   The Sub Jet construction uses the exists jet of periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsThetaSublatticeJetNeZero.lean#L43-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsThetaSublatticeJetNeZero.lean#L43-L93

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_49.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslateJetNeZero
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_13.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBasisSpanEqOfCommensurable
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HermFormDiagonalEq
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Definitions.hex_6a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CoeffEqZeroOfOrthonormal
import Definitions.hex_a2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaSublatticeJetNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SubJet
noncomputable section
open Complex ReciprocityTheory.ChartRestriction.G.I2
open scoped Classical

theorem GlobalTheory.Dict.SubJet.exists_jet_of_periods {ι A : Type} [Fintype ι] [AddCommGroup A] (p : A →+ EuclideanSpace ℂ ι)
    (hp : Function.Injective p) (b : Module.Basis (Fin (2 * Fintype.card ι)) ℝ (EuclideanSpace ℂ ι))
    (hb : ∀ y, y ∈ lat b ↔ ∃ a, p a = y) (hint : ∀ a a', ∃ k : ℤ, (Hf (p a) (p a')).im = k)
    (hperf : ∀ φ : A →+ ℤ, ∃ a, ∀ a', (φ a' : ℝ) = (Hf (p a) (p a')).im) (Q : A → ℝ)
    (hQ : ∀ a a', ∃ k : ℤ, Q (a + a') = Q a + Q a' - (Hf (p a) (p a')).im + 2 * k)
    (q : ℕ) (P : MvPolynomial ι ℂ) (hP : P ≠ 0) (hq : 3 * P.totalDegree + 2 ≤ q) {s : ℂ} (hs : s ≠ 0) :
    ∃ G : EuclideanSpace ℂ ι → ℂ, Differentiable ℂ G ∧
      (∀ a v, G (v + p a) = cexp (Real.pi * I * (q * Q a : ℝ)) *
        cexp (q * Real.pi * Hf v (p a) + q * Real.pi * Hf (p a) (p a) / 2) * G v) ∧
      polyDeriv P (fun i => s • EuclideanSpace.single i 1) G 0 ≠ 0 := by sorry
