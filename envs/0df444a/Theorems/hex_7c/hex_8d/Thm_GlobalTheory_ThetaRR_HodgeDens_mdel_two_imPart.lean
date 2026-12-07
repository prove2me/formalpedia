-- Prove2me | Theorems.hex_7c.hex_8d.Thm_GlobalTheory_ThetaRR_HodgeDens_mdel_two_imPart
-- name    : GlobalTheory.ThetaRR.HodgeDens.mdel_two_imPart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:29:42.600365+00:00
-- url     : https://prove2.me/theorems/7c8db772-f403-539e-bed6-0204d4ddb138
-- title:
--   Hodge Dens: mdel two im Part
-- statement:
--   The Hodge Dens construction uses the mdel two im Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernDensitySiegelPeriod.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernDensitySiegelPeriod.lean#L39-L53

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_dd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernOneEqNegDdcLogDet
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_7a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensitySiegelPeriod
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
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR GlobalTheory.HermFrame
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart cov per)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.ThetaRR GlobalTheory.ThetaRR.HodgeDens
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
  {τ C : E → Matrix (Fin g) (Fin g) ℂ} {z : E}

theorem GlobalTheory.ThetaRR.HodgeDens.mdel_two_imPart (h : ∀ a b, ContDiffAt ℂ 2 (fun x => τ x a b) z) (ξ : E) :
    mdel (fun x => (2 : ℂ) • imPart τ x) z ξ = (-Complex.I) • mdel τ z ξ ∧
      mdbar (fun x => (2 : ℂ) • imPart τ x) z ξ = Complex.I • (mdel τ z ξ)ᴴᵀ := by sorry
