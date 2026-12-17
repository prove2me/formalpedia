-- Prove2me | Theorems.hex_89.hex_10.Thm_GlobalTheory_ChernCoord_charpolyRev_mem
-- name    : GlobalTheory.ChernCoord.charpolyRev_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:32:15.945222+00:00
-- url     : https://prove2.me/theorems/8910126f-1f78-54a3-961f-e2fb88860943
-- title:
--   Chern Coord: charpoly Rev mem
-- statement:
--   The Chern Coord construction uses the charpoly Rev mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyIsHomogeneous.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyIsHomogeneous.lean#L47-L60

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyIsHomogeneous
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
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.ChernCoord

theorem GlobalTheory.ChernCoord.charpolyRev_mem {σ r : Type} [Fintype r] [DecidableEq r] (M : Matrix r r (MvPolynomial σ ℂ))
    (hM : ∀ i j, (M i j).IsHomogeneous 1) : M.charpolyRev ∈ gradedSubring σ := by sorry
