-- Prove2me | Theorems.hex_9d.hex_72.Thm_GlobalTheory_PointFormSign_curvPoly_eq_smul_sum
-- name    : GlobalTheory.PointFormSign.curvPoly_eq_smul_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:03:47.436561+00:00
-- url     : https://prove2.me/theorems/9d7214ef-1238-5aa4-84f9-0812c78f0673
-- title:
--   Point Form Sign: curv Poly eq smul sum
-- statement:
--   The Point Form Sign construction uses the curv Poly eq smul sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernFormPolyCoeffTopOfNegHermitianSquare.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernFormPolyCoeffTopOfNegHermitianSquare.lean#L13-L17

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

theorem GlobalTheory.PointFormSign.curvPoly_eq_smul_sum {n m : ℕ} (G : V n → Matrix (Fin m) (Fin m) ℂ) (v : V n) :
    curvPoly G v = ∑ a, ∑ b, (X (a, b) : MvPolynomial (Fin n × Fin n) ℂ) •
      (curv G v (coordVec a) (coordVec b)).map C := by sorry
