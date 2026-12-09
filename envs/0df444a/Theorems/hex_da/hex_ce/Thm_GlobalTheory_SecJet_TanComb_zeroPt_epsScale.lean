-- Prove2me | Theorems.hex_da.hex_ce.Thm_GlobalTheory_SecJet_TanComb_zeroPt_epsScale
-- name    : GlobalTheory.SecJet.TanComb.zeroPt_epsScale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:32:22.422489+00:00
-- url     : https://prove2.me/theorems/daceb2ba-0b4e-526f-9bab-0791c6aea39f
-- title:
--   Tan Comb: zero Pt eps Scale
-- statement:
--   The Tan Comb construction uses the zero Pt eps Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentLinearCombinationIsTangent.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentLinearCombinationIsTangent.lean#L34-L41

import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_94.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
noncomputable section
open GlobalTheory GlobalTheory.SecJet GlobalTheory.SecJet.TanComb
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} [GrpObj G]

theorem GlobalTheory.SecJet.TanComb.zeroPt_epsScale (c : R) : zeroPt ≫ epsScale R c = zeroPt := by sorry
