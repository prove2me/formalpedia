-- Prove2me | Theorems.hex_9c.hex_c5.Thm_GlobalTheory_GrCl_Normal_pr_sum
-- name    : GlobalTheory.GrCl.Normal.pr_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:57:21.795375+00:00
-- url     : https://prove2.me/theorems/9cc5b449-b07a-5fdc-b305-a7029c7121c6
-- title:
--   Normal: pr sum
-- statement:
--   The Normal construction uses the pr sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannCellCoordinatesExist.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannCellCoordinatesExist.lean#L139-L140

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_5e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinates
import Definitions.hex_93.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellCoordinatesExist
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

theorem GlobalTheory.GrCl.Normal.pr_sum (h : LeftInv D c) (t : Fin m → K) (i : Fin m) : pr (D i) (∑ j, t j • c j) = t i := by sorry
