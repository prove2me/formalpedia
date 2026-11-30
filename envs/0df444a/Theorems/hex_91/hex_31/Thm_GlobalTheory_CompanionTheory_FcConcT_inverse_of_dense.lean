-- Prove2me | Theorems.hex_91.hex_31.Thm_GlobalTheory_CompanionTheory_FcConcT_inverse_of_dense
-- name    : GlobalTheory.CompanionTheory.FcConcT.inverse_of_dense
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:55:33.539143+00:00
-- url     : https://prove2.me/theorems/9131ee29-42e9-5b77-a3a9-6fd6abc18a26
-- title:
--   Fc Conc T: inverse of dense
-- statement:
--   The Fc Conc T construction uses the inverse of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L42-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L42-L85

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.CompanionTheory.FcConcT.inverse_of_dense [CompleteSpace H] (M : Submodule ℂ H) (Ω : M →ₗ[ℂ] M) (D : Submodule ℂ H)
    (hDM : D ≤ M) (hD : Dense (D : Set H))
    (hsym : ∀ x y : M, ⟪(Ω x : H), y⟫_ℂ = ⟪(x : H), Ω y⟫_ℂ)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (hTD : ∀ d : D, T ((d : H) + (Ω (Ω ⟨d, hDM d.2⟩) : H)) = d)
    (hTM : ∀ x : M, ∃ v : M, (v : H) = T x ∧ (Ω v : H) = T (Ω x)) :
    (∀ x : M, ∃ v : M, (v : H) = T x ∧ (v : H) + (Ω (Ω v) : H) = x) ∧
      ∀ x : M, T ((x : H) + (Ω (Ω x) : H)) = x := by sorry
