-- Prove2me | Theorems.hex_7b.hex_41.Thm_GlobalTheory_GrCl_Normal_coord
-- name    : GlobalTheory.GrCl.Normal.coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:45:12.378484+00:00
-- url     : https://prove2.me/theorems/7b4116a0-5799-533f-be34-1a594c2d3a13
-- title:
--   Normal: coord
-- statement:
--   The Normal construction uses the coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannCellCoordinatesExist.lean#L142-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannCellCoordinatesExist.lean#L142-L146

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_5e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinates
import Definitions.hex_93.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellCoordinatesExist
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
open GlobalTheory GlobalTheory.GrCl GlobalTheory.GrCl.Normal
variable {K : Type} [Field K]
variable {m n : ℕ} {D c : Fin m → Fin n → K}

theorem GlobalTheory.GrCl.Normal.coord (h : LeftInv D c) {b : ℕ} {v : Fin n → K} (hv : v ∈ initSpan K c b) :
    (∀ i : Fin m, b ≤ (i : ℕ) → pr (D i) v = 0) ∧ ∑ i, pr (D i) v • c i = v := by sorry
