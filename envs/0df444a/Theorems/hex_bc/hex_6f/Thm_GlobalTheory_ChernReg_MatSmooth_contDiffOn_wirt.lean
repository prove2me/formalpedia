-- Prove2me | Theorems.hex_bc.hex_6f.Thm_GlobalTheory_ChernReg_MatSmooth_contDiffOn_wirt
-- name    : GlobalTheory.ChernReg.MatSmooth.contDiffOn_wirt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:19:23.354+00:00
-- url     : https://prove2.me/theorems/bc6f1b90-a1fc-5c8f-9c88-343ffe479756
-- title:
--   Mat Smooth: cont Diff On wirt
-- statement:
--   The Mat Smooth construction uses the cont Diff On wirt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartMatrixSmoothInvertible.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartMatrixSmoothInvertible.lean#L41-L47

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_46.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixSmoothInvertible
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernReg GlobalTheory.ChernReg.MatSmooth
open ReciprocityTheory.L2DbarEstimates

theorem GlobalTheory.ChernReg.MatSmooth.contDiffOn_wirt {d : ℕ} {O : Set (V d)} (hO : IsOpen O) {h : V d → ℂ} (hh : ContDiffOn ℝ ∞ h O)
    (j : Fin d) : ContDiffOn ℝ ∞ (wd d j h) O ∧ ContDiffOn ℝ ∞ (wdb d j h) O := by sorry
