-- Prove2me | Theorems.hex_6c.hex_e3.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_skw_I
-- name    : GlobalTheory.CompanionTheory.RealCount.DerivRep.skw_I
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:22:11.878855+00:00
-- url     : https://prove2.me/theorems/6ce3d37a-2c8e-5134-92b6-3d28ac119126
-- title:
--   Deriv Rep: skw I
-- statement:
--   The Deriv Rep construction uses the skw I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCompactLieAction.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCompactLieAction.lean#L40-L41

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_eb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.DerivRep
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCount.DerivRep.skw_I {X : (Mn n)} (hX : Xᴴ = -X) : skw (Complex.I • X) = 0 := by sorry
