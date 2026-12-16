-- Prove2me | Theorems.hex_69.hex_e3.Thm_GlobalTheory_CMTypeCard_card_psi_eq_half
-- name    : GlobalTheory.CMTypeCard.card_psi_eq_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:05:20.790895+00:00
-- url     : https://prove2.me/theorems/69e3f6f8-09a4-52ca-a64d-33a471d09599
-- title:
--   CMType Card: card psi eq half
-- statement:
--   The CMType Card construction uses the card psi eq half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardCmTypeEmbeddingsFixingRootEqHalfFinrank.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardCmTypeEmbeddingsFixingRootEqHalfFinrank.lean#L8-L23

import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_cc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardCmTypeEmbeddingsFixingRootEqHalfFinrank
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
open GlobalTheory GlobalTheory.CMTypeCard

theorem GlobalTheory.CMTypeCard.card_psi_eq_half : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E),
    Fintype.card (GlobalTheory.AllWt.Psi H) = Module.finrank ℚ E / 2 := by sorry
