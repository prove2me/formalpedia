-- Prove2me | Theorems.hex_5b.hex_73.Thm_GlobalTheory_FlagTan_det_eq_prod_diag_of_height
-- name    : GlobalTheory.FlagTan.det_eq_prod_diag_of_height
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:58:05.274363+00:00
-- url     : https://prove2.me/theorems/5b736089-dd7f-55b4-9513-13c6966b35db
-- title:
--   Flag Tan: det eq prod diag of height
-- statement:
--   The Flag Tan construction uses the det eq prod diag of height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetEqProdDiagOfHeight.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetEqProdDiagOfHeight.lean#L17-L33

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_00.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieCombIffIsCombAt
import Definitions.hex_d2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetEqProdDiagOfHeight
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt
open TrivSqZeroExt hiding map lift
open scoped Classical
open GlobalTheory GlobalTheory.FlagTan

theorem GlobalTheory.FlagTan.det_eq_prod_diag_of_height {m R : Type} [Fintype m] [DecidableEq m] [CommRing R] (P : Matrix m m R)
    (b : m → ℤ) (h : ∀ k j, P k j ≠ 0 → k = j ∨ b j < b k) : P.det = ∏ k, P k k := by sorry
