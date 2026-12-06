-- Prove2me | Theorems.hex_d0.hex_49.Thm_GlobalTheory_PointFormSign_sqPoly_eq_smul_sum
-- name    : GlobalTheory.PointFormSign.sqPoly_eq_smul_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:04:57.139401+00:00
-- url     : https://prove2.me/theorems/d0497745-436a-5139-8e2a-7c9ccd21bf18
-- title:
--   Point Form Sign: sq Poly eq smul sum
-- statement:
--   The Point Form Sign construction uses the sq Poly eq smul sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernFormPolyCoeffTopOfNegHermitianSquare.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernFormPolyCoeffTopOfNegHermitianSquare.lean#L19-L23

import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_6e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernFormPolyCoeffTopOfNegHermitianSquare
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointFormSign

theorem GlobalTheory.PointFormSign.sqPoly_eq_smul_sum {n m r : ℕ} (T : V n →ₗ[ℂ] Matrix (Fin m) (Fin r) ℂ) :
    sqPoly T = ∑ a, ∑ b, (X (a, b) : MvPolynomial (Fin n × Fin n) ℂ) •
      (T (coordVec a) * (T (coordVec b))ᴴ).map C := by sorry
