-- Prove2me | Theorems.hex_7c.hex_70.Thm_GlobalTheory_FlagEmb_Overlap_inBlock_cellVec
-- name    : GlobalTheory.FlagEmb.Overlap.inBlock_cellVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:38:20.260034+00:00
-- url     : https://prove2.me/theorems/7c709009-5f61-54f7-a114-5ebb8ecf00c3
-- title:
--   Overlap: in Block cell Vec
-- statement:
--   The Overlap construction uses the in Block cell Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RangeInterCellOpenSubset.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RangeInterCellOpenSubset.lean#L22-L24

import Mathlib
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagCellOfNonvanishingLeadingMinorsStatement
import Definitions.hex_ee.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagCellPointEqOfTriangularFramesStatement
import Definitions.hex_d9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RangeInterCellOpenSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.Overlap

theorem GlobalTheory.FlagEmb.Overlap.inBlock_cellVec {T : Type} {m : T → ℕ} {S : Type} [CommRing S] {ι : Type} {c c' : Let m → ι → S}
    (h : InBlock c c') (w : Pm m) (x : CellVar m → S) : InBlock c (cellVec c' w x) := by sorry
