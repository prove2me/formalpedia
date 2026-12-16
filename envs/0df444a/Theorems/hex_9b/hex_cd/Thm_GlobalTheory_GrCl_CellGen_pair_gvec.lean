-- Prove2me | Theorems.hex_9b.hex_cd.Thm_GlobalTheory_GrCl_CellGen_pair_gvec
-- name    : GlobalTheory.GrCl.CellGen.pair_gvec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:57:44.627583+00:00
-- url     : https://prove2.me/theorems/9bcda85b-f304-57a2-9f68-8f258cce5214
-- title:
--   Cell Gen: pair gvec
-- statement:
--   The Cell Gen construction uses the pair gvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellCoordinatePolynomialsSurjective.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellCoordinatePolynomialsSurjective.lean#L15-L28

import Mathlib
import Definitions.hex_5e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinates
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_73.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellCoordinatePolynomialsSurjective
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.GrCl GlobalTheory.GrCl.CellGen
variable {S : Type} [CommRing S] {m a k b N : ℕ}

theorem GlobalTheory.GrCl.CellGen.pair_gvec (D c : Fin m → Fin (N + 1) → S) (h : LeftInv D c) (w : GPm m a b) (x : GVar m a k b → S)
    (j l : Fin m) : ∑ r, D (w.1 j) r * gvec c w x l r = gcell x j l := by sorry
