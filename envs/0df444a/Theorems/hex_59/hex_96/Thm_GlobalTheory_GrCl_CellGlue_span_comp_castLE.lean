-- Prove2me | Theorems.hex_59.hex_96.Thm_GlobalTheory_GrCl_CellGlue_span_comp_castLE
-- name    : GlobalTheory.GrCl.CellGlue.span_comp_castLE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:44:49.340053+00:00
-- url     : https://prove2.me/theorems/59969eb4-223a-569d-9d19-42ece3d57411
-- title:
--   Cell Glue: span comp cast LE
-- statement:
--   The Cell Glue construction uses the span comp cast LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellCoordinatesBaseChange.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellCoordinatesBaseChange.lean#L35-L44

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_41.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellSpanPreservedStatement
import Definitions.hex_f5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellCoordinatesExistStatement
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependentStatement
import Definitions.hex_26.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellCoordinatesBaseChange
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GrCl GlobalTheory.GrCl.CellGlue

theorem GlobalTheory.GrCl.CellGlue.span_comp_castLE {S : Type} [CommRing S] {Q : Type} [AddCommGroup Q] [Module S Q] {m k : ℕ} (hk : k ≤ m)
    (v : Fin m → Q) : Submodule.span S (Set.range (v ∘ Fin.castLE hk)) = initSpan S v k := by sorry
