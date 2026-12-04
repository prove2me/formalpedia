-- Prove2me | Theorems.hex_b2.hex_b3.Thm_GlobalTheory_GivenXi_formLev_norm_le
-- name    : GlobalTheory.GivenXi.formLev_norm_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:54:45.718431+00:00
-- url     : https://prove2.me/theorems/b2b33516-690b-5b67-8db6-86157926d865
-- title:
--   Given Xi: form Lev norm le
-- statement:
--   The Given Xi construction uses the form Lev norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelFormCutoffTendstoBelow.lean#L69-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelFormCutoffTendstoBelow.lean#L69-L118

import Mathlib
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_9f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaFinsetSumSmulOfXiExists
import Definitions.hex_aa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelFormCutoffTendstoBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GivenXi
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JCx2 Formalism.FourierDecayAlt.P.JCx4
open scoped ComplexConjugate

theorem GlobalTheory.GivenXi.formLev_norm_le (hΞ : B.XiExists) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P0 : M.Par)
    (T : D.LevTower P0.k P0.r Wp Wq) (s : ℂ) (j : Fin (P0.r + 1)) (w : List C.Letter) (A : ℝ)
    (hA : P5.Auser P0 w.length + 1 ≤ A) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ (u v : Wd.Ix (Fin w.length) → B.Mat P0.k (P0.r - j) → (Wq →L[ℂ] Wp)) (cu cv : ℝ),
      (∀ b, CCle (A - 1) (5 + (2 * (P0.r - (j : ℕ)) + P0.k + 1) * w.length) (u b) cu) →
      (∀ a, CCle (A - 1 - 2 * (w.length : ℝ)) 5 (v a) cv) →
      ‖D.formLev T s j w u v‖ ≤ Cf * cu * cv := by sorry
