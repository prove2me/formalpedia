-- Prove2me | Theorems.hex_c8.hex_e5.Thm_GlobalTheory_HodgeDomain_DdcChain_anti_eq_sum
-- name    : GlobalTheory.HodgeDomain.DdcChain.anti_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:48:07.074559+00:00
-- url     : https://prove2.me/theorems/c8e58886-1b44-5a08-9b04-c05729ed0bab
-- title:
--   Ddc Chain: anti eq sum
-- statement:
--   The Ddc Chain construction uses the anti eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DdcCompositionLeviForm.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DdcCompositionLeviForm.lean#L16-L25

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_9f.hex_63.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_RhGradFPfA
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DdcCompositionLeviForm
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
noncomputable section
open GlobalTheory GlobalTheory.HodgeDomain GlobalTheory.HodgeDomain.DdcChain
open ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up.RGF ReciprocityTheory.L2DbarEstimates.Y Topology

theorem GlobalTheory.HodgeDomain.DdcChain.anti_eq_sum (n : ℕ) (D : V n →L[ℝ] ℂ) (c : V n) :
    (D c + Complex.I * D (Complex.I • c)) / 2 =
      ∑ k, (D (bas n k) + Complex.I * D (Complex.I • bas n k)) / 2 * (starRingEnd ℂ) (c k) := by sorry
