-- Prove2me | Theorems.hex_5e.hex_c0.Thm_Formalism_FourierDecayAlt_P_CutBP_PolTop_weight_threshold_budget_inequality
-- name    : Formalism.FourierDecayAlt.P.CutBP.PolTop.weight_threshold_budget_inequality
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:43:24.428485+00:00
-- url     : https://prove2.me/theorems/5ec00342-5afb-53a9-b0fe-f8122d4dc70d
-- title:
--   Pol Top: weight threshold budget inequality
-- statement:
--   The Pol Top construction uses the weight threshold budget inequality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolTop.lean#L211-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolTop.lean#L211-L276

import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
import Definitions.hex_99.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.PolTop
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.PolTop.weight_threshold_budget_inequality (c₃ Cb A : ℝ) (r k N L o κ : ℕ) (hL : L ≤ N)
    (ho : (o : ℝ) ≤ Cb * (L : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ)) (hκ : (κ : ℝ) ≤ Cb * ((r : ℝ) + 1) * (o : ℝ))
    (hA : (|c₃| + 5 * max Cb 0 + max Cb 0 ^ 2) * ((r : ℝ) + 1) ^ 4 *
      ((N : ℝ) * (2 * (r : ℝ) + k + 1) ^ 2 + (2 * (r : ℝ) + k + 1) ^ 3) ≤ A) :
    c₃ * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) + 1) ≤
      A - 2 * ((r : ℝ) + 1) * o - ((κ : ℝ) + 3 * ((r : ℝ) + 1) * o) := by sorry
