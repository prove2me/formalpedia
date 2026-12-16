-- Prove2me | Theorems.hex_88.hex_9c.Thm_GlobalTheory_DetLine_WedgeCoord_exists_proj
-- name    : GlobalTheory.DetLine.WedgeCoord.exists_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:19:12.007501+00:00
-- url     : https://prove2.me/theorems/889c8a1a-e11d-5859-8494-dd0789c0253f
-- title:
--   Wedge Coord: exists proj
-- statement:
--   The Wedge Coord construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomologyWedgeCoordinateNonzero.lean#L65-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomologyWedgeCoordinateNonzero.lean#L65-L81

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_78.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomologyWedgeCoordinateNonzero
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_75.hex_0d.Thm_GlobalTheory_ClassWeight_exists_proj
import Theorems.hex_fa.hex_a9.Thm_GlobalTheory_SharpObj_exists_proj
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.WedgeCoord
variable {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ)

theorem GlobalTheory.DetLine.WedgeCoord.exists_proj (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (herm Hm z z).re) {p : ℕ}
    (V : Fin p → Fin g → ℂ) (y : Fin g → ℂ) :
    ∃ a : Fin p → ℂ, ∀ i, herm Hm (y - ∑ m, a m • V m) (V i) = 0 := by sorry
