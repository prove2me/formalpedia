-- Prove2me | Theorems.hex_5d.hex_08.Thm_GlobalTheory_SchurUnitary_mem_sp
-- name    : GlobalTheory.SchurUnitary.mem_sp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:28:54.355994+00:00
-- url     : https://prove2.me/theorems/5d08bd56-9a45-56d9-bfb8-a3f8c6e1bf13
-- title:
--   Schur Unitary: mem sp
-- statement:
--   The Schur Unitary construction uses the mem sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticFixingIWithDerivative.lean#L65-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticFixingIWithDerivative.lean#L65-L98

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Definitions.hex_eb.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticFixingIWithDerivative
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
noncomputable section
open GlobalTheory GlobalTheory.SchurUnitary
variable {g : ℕ}

theorem GlobalTheory.SchurUnitary.mem_sp (k : Matrix.unitaryGroup (Fin g) ℂ) :
    fromBlocks (k.1.map Complex.re) (k.1.map Complex.im) (-(k.1.map Complex.im))
      (k.1.map Complex.re) ∈ symplecticGroup (Fin g) ℝ := by sorry
