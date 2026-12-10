-- Prove2me | Theorems.hex_97.hex_29.Thm_GlobalTheory_UnipKill_skew_eq_sum_rk1_of_finrank
-- name    : GlobalTheory.UnipKill.skew_eq_sum_rk1_of_finrank
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:36:22.519516+00:00
-- url     : https://prove2.me/theorems/9729e30e-3d1a-53b8-9db5-b2122dd21285
-- title:
--   Unip Kill: skew eq sum rk1 of finrank
-- statement:
--   The Unip Kill construction uses the skew eq sum rk1 of finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SkewEqSumRankOneIsotropic.lean#L9-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SkewEqSumRankOneIsotropic.lean#L9-L79

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_6a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonzeroHermOfSkewStatement
import Definitions.hex_26.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SkewEqSumRankOneIsotropic
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
open GlobalTheory GlobalTheory.UnipKill

theorem GlobalTheory.UnipKill.skew_eq_sum_rk1_of_finrank (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
    (G : Matrix (Fin N) (Fin N) E) (κ : E) (hG : ∀ a b, cc (G a b) = G b a) (hdet : G.det ≠ 0)
    (hκ : cc κ = -κ) (hκ0 : κ ≠ 0) :
    ∀ r, ∀ (W : Submodule E (Fin N → E)), Module.finrank E W = r →
      (∀ u ∈ W, ∀ v ∈ W, herm G u v = 0) → ∀ n : Matrix (Fin N) (Fin N) E, IsSkew G n →
      (∀ y, n.mulVec y ∈ W) → ∃ (d : ℕ) (ξ : Fin d → Fin N → E) (t : Fin d → E),
        (∀ j, ξ j ∈ W) ∧ (∀ j, cc (t j) = t j) ∧ n = ∑ j, (t j * κ) • rk1 G (ξ j) (ξ j) := by sorry
