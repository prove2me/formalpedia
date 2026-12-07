-- Prove2me | Theorems.hex_68.hex_46.Thm_GlobalTheory_SiegelAffine_block_mem
-- name    : GlobalTheory.SiegelAffine.block_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:29:19.647933+00:00
-- url     : https://prove2.me/theorems/684617db-ee49-59c3-828d-a3a407d0bd49
-- title:
--   Siegel Affine: block mem
-- statement:
--   The Siegel Affine construction uses the block mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionFormulaAndDerivative.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionFormulaAndDerivative.lean#L37-L46

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Definitions.hex_f4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionFormulaAndDerivative
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open GlobalTheory GlobalTheory.SiegelAffine

theorem GlobalTheory.SiegelAffine.block_mem {g : ℕ} (A X : Matrix (Fin g) (Fin g) ℝ) (hA : IsUnit A) (hX : X.IsSymm) :
    Matrix.fromBlocks A (X * (A⁻¹)ᵀ) 0 (A⁻¹)ᵀ ∈ Matrix.symplecticGroup (Fin g) ℝ := by sorry
