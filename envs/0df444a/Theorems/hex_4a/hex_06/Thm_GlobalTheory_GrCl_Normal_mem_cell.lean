-- Prove2me | Theorems.hex_4a.hex_06.Thm_GlobalTheory_GrCl_Normal_mem_cell
-- name    : GlobalTheory.GrCl.Normal.mem_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:58:25.035833+00:00
-- url     : https://prove2.me/theorems/4a06fe51-abb2-50ad-90bb-a14b599e915f
-- title:
--   Normal: mem cell
-- statement:
--   The Normal construction uses the mem cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannCellCoordinatesExist.lean#L225-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannCellCoordinatesExist.lean#L225-L258

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_5e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinates
import Definitions.hex_93.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellCoordinatesExist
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

theorem GlobalTheory.GrCl.Normal.mem_cell {a k b : ℕ} (hk : k ≤ m) {u : Fin k → Fin n → K} (hak : a ≤ k) (h : LeftInv D c)
    (h1 : initSpan K c a ≤ Submodule.span K (Set.range u))
    (h2 : Submodule.span K (Set.range u) ≤ initSpan K c b) (w : GPm m a b)
    (hd : (Matrix.of fun l l' : Fin k => pr (D (w.1 (Fin.castLE hk l'))) (u l)).det ≠ 0) :
    ∃ x : GVar m a k b → K, Submodule.span K (Set.range u) = initSpan K (gvec c w x) k := by sorry
