-- Prove2me | Theorems.hex_52.hex_7f.Thm_GlobalTheory_SiegelDens_trace_congr
-- name    : GlobalTheory.SiegelDens.trace_congr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:28:58.339932+00:00
-- url     : https://prove2.me/theorems/527f7bae-6458-5234-bdde-2c7ea97e7353
-- title:
--   Siegel Dens: trace congr
-- statement:
--   The Siegel Dens construction uses the trace congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelDensityInvariantAffine.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelDensityInvariantAffine.lean#L35-L43

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelDensityInvariantAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SiegelDens
variable {g : ℕ}

theorem GlobalTheory.SiegelDens.trace_congr (B Y Z W : Matrix (Fin g) (Fin g) ℂ) (hB : IsUnit B.det) :
    ((B * Y * Bᵀ)⁻¹ * (B * Z * Bᵀ) * (B * Y * Bᵀ)⁻¹ * (B * W * Bᵀ)).trace
      = (Y⁻¹ * Z * Y⁻¹ * W).trace := by sorry
