-- Prove2me | Theorems.hex_58.hex_dc.Thm_GlobalTheory_InvHermSiegel_im_i
-- name    : GlobalTheory.InvHermSiegel.im_i
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:32:38.009455+00:00
-- url     : https://prove2.me/theorems/58dc6c93-51de-5225-8c8a-a44f8b787d01
-- title:
--   Inv Herm Siegel: im i
-- statement:
--   The Inv Herm Siegel construction uses the im i property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticInvariantHermitianFunction.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticInvariantHermitianFunction.lean#L86-L90

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Definitions.hex_76.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefEqMulTransposeStatement
import Definitions.hex_68.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionFormulaAndDerivativeStatement
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticFixingIWithDerivativeStatement
import Definitions.hex_b8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelDensityInvariantAffineStatement
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticInvariantHermitianFunction
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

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
open GlobalTheory GlobalTheory.InvHermSiegel

theorem GlobalTheory.InvHermSiegel.im_i (g : ℕ) : ((Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map fun t => (t.im : ℂ)) = 1 := by sorry
