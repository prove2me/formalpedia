-- Prove2me | Theorems.hex_5d.hex_23.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_dA_conj
-- name    : GlobalTheory.CompanionTheory.RealCount.DerivRep.dA_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:22:09.575597+00:00
-- url     : https://prove2.me/theorems/5d23cba0-4c4e-5275-8efa-1b6154342b9e
-- title:
--   Deriv Rep: d A conj
-- statement:
--   The Deriv Rep construction uses the d A conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCompactLieAction.lean#L157-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCompactLieAction.lean#L157-L178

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
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  (ρ : (Un n) →* (H →L[ℂ] H))
variable {ρ}

theorem GlobalTheory.CompanionTheory.RealCount.DerivRep.dA_conj (hρ : Continuous ρ) (k : (Un n)) {X : (Mn n)} (hX : Xᴴ = -X)
    (h : ((k : (Mn n)) * X * star (k : (Mn n)))ᴴ = -((k : (Mn n)) * X * star (k : (Mn n)))) :
    dA ρ ((k : (Mn n)) * X * star (k : (Mn n))) h = ρ k * dA ρ X hX * ρ k⁻¹ := by sorry
