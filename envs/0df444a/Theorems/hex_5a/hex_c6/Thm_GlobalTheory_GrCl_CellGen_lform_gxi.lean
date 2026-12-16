-- Prove2me | Theorems.hex_5a.hex_c6.Thm_GlobalTheory_GrCl_CellGen_lform_gxi
-- name    : GlobalTheory.GrCl.CellGen.lform_gxi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:49:34.349817+00:00
-- url     : https://prove2.me/theorems/5ac60900-27ed-5cc7-baec-93274bdeb8fd
-- title:
--   Cell Gen: lform gxi
-- statement:
--   The Cell Gen construction uses the lform gxi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellCoordinatePolynomialsSurjective.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellCoordinatePolynomialsSurjective.lean#L44-L55

import Mathlib
import Definitions.hex_5e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinates
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_73.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellCoordinatePolynomialsSurjective
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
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

theorem GlobalTheory.GrCl.CellGen.lform_gxi (hk : k ≤ m) (D c : Fin m → Fin (N + 1) → S) (h : LeftInv D c) (w : GPm m a b) (j : Fin k → Fin m) :
    ∑ q, (MvPolynomial.C : S →+* MvPolynomial (GVar m a k b) S) (lform D (w.1 ∘ j) q) * gxi a b hk c w q =
      (Matrix.of fun l l' => gcell (MvPolynomial.X : GVar m a k b → MvPolynomial (GVar m a k b) S) (j l')
        (Fin.castLE hk l)).det := by sorry
