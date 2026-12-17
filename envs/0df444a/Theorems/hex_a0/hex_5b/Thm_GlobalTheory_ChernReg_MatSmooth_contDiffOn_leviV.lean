-- Prove2me | Theorems.hex_a0.hex_5b.Thm_GlobalTheory_ChernReg_MatSmooth_contDiffOn_leviV
-- name    : GlobalTheory.ChernReg.MatSmooth.contDiffOn_leviV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:19:32.251313+00:00
-- url     : https://prove2.me/theorems/a05b8378-ad2c-5976-8c6f-b210054477eb
-- title:
--   Mat Smooth: cont Diff On levi V
-- statement:
--   The Mat Smooth construction uses the cont Diff On levi V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartMatrixSmoothInvertible.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartMatrixSmoothInvertible.lean#L49-L53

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

theorem GlobalTheory.ChernReg.MatSmooth.contDiffOn_leviV {d : ℕ} {O : Set (V d)} (hO : IsOpen O) {g : V d → ℂ} (hg : ContDiffOn ℝ ∞ g O)
    (ξ : Fin d → ℂ) : ContDiffOn ℝ ∞ (fun v => leviV d g v ξ) O := by sorry
