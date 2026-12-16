-- Prove2me | Theorems.hex_5d.hex_fe.Thm_GlobalTheory_ShFam_SmoothPull_dAnti_congr
-- name    : GlobalTheory.ShFam.SmoothPull.dAnti_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:30:39.829965+00:00
-- url     : https://prove2.me/theorems/5dfe52ad-e930-5364-8c95-a4e6405c4ce7
-- title:
--   Smooth Pull: d Anti congr
-- statement:
--   The Smooth Pull construction uses the d Anti congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothPullbackToFrameDomain.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothPullbackToFrameDomain.lean#L26-L29

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_85.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DdcCompositionLeviFormStatement
import Definitions.hex_71.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvaluationHolomorphicOnFramesStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_20.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPullbackToFrameDomain
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.SmoothPull
variable {ι : Type} [Fintype ι] {p q : ℕ}

theorem GlobalTheory.ShFam.SmoothPull.dAnti_congr {F G : Pt ι p q → ℂ} {z : Pt ι p q}
    (h : (fun v => F (unflat v)) =ᶠ[𝓝 (flat z)] fun v => G (unflat v)) (ξ : Pt ι p q) :
    dAnti F z ξ = dAnti G z ξ := by sorry
