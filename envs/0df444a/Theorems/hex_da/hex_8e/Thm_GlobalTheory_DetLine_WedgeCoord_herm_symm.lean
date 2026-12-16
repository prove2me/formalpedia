-- Prove2me | Theorems.hex_da.hex_8e.Thm_GlobalTheory_DetLine_WedgeCoord_herm_symm
-- name    : GlobalTheory.DetLine.WedgeCoord.herm_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:09:53.474574+00:00
-- url     : https://prove2.me/theorems/da8e544f-4b1c-50a2-b09e-49b12146c602
-- title:
--   Wedge Coord: herm symm
-- statement:
--   The Wedge Coord construction uses the herm symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomologyWedgeCoordinateNonzero.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomologyWedgeCoordinateNonzero.lean#L34-L37

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_78.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomologyWedgeCoordinateNonzero
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm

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

theorem GlobalTheory.DetLine.WedgeCoord.herm_symm (hH : Hm.IsHermitian) (z w : Fin g → ℂ) : herm Hm z w = star (herm Hm w z) := by sorry
