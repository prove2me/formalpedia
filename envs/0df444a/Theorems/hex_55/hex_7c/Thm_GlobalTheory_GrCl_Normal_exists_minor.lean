-- Prove2me | Theorems.hex_55.hex_7c.Thm_GlobalTheory_GrCl_Normal_exists_minor
-- name    : GlobalTheory.GrCl.Normal.exists_minor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:58:38.001826+00:00
-- url     : https://prove2.me/theorems/557c9224-2010-5f86-9fa7-563b85b9c7be
-- title:
--   Normal: exists minor
-- statement:
--   The Normal construction uses the exists minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannCellCoordinatesExist.lean#L72-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannCellCoordinatesExist.lean#L72-L122

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_5e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinates
import Definitions.hex_93.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellCoordinatesExist
import Theorems.hex_8f.hex_55.Thm_GlobalTheory_AbLaw_Seesaw_exists_minor
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ac.hex_32.Thm_GlobalTheory_Reg_CellChart_exists_minor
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

theorem GlobalTheory.GrCl.Normal.exists_minor {m a k b : ℕ} (hak : a ≤ k) (hkb : k ≤ b) (hk : k ≤ m) (P : Fin k → Fin m → K)
    (hr : LinearIndependent K P) (h0 : ∀ l (i : Fin m), b ≤ (i : ℕ) → P l i = 0)
    (hc : LinearIndepOn K (fun i l => P l i) {i : Fin m | (i : ℕ) < a}) :
    ∃ w : GPm m a b, (Matrix.of fun l l' : Fin k => P l (w.1 (Fin.castLE hk l'))).det ≠ 0 := by sorry
