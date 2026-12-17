-- Prove2me | Theorems.hex_b1.hex_fb.Thm_GlobalTheory_T_card_cmTypeEmbeddingsFixingRoot_eq_half_finrank
-- name    : GlobalTheory.T.card_cmTypeEmbeddingsFixingRoot_eq_half_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:10:26.629639+00:00
-- url     : https://prove2.me/theorems/b1fb297a-967b-5621-8791-75034887e8da
-- title:
--   T: card cm Type Embeddings Fixing Root eq half finrank
-- statement:
--   The T construction uses the card cm Type Embeddings Fixing Root eq half finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardCmTypeEmbeddingsFixingRootEqHalfFinrankStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardCmTypeEmbeddingsFixingRootEqHalfFinrankStatement.lean#L9-L10

import Mathlib
import Definitions.hex_cc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardCmTypeEmbeddingsFixingRootEqHalfFinrank
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardCmTypeEmbeddingsFixingRootEqHalfFinrankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_cmTypeEmbeddingsFixingRoot_eq_half_finrank : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E), Fintype.card (GlobalTheory.AllWt.Psi H) = Module.finrank ℚ E / 2 := by sorry
