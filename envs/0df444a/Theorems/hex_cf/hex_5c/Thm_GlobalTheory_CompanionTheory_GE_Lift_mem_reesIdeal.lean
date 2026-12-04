-- Prove2me | Theorems.hex_cf.hex_5c.Thm_GlobalTheory_CompanionTheory_GE_Lift_mem_reesIdeal
-- name    : GlobalTheory.CompanionTheory.GE.Lift.mem_reesIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:25:42.442583+00:00
-- url     : https://prove2.me/theorems/cf5cef5e-edfe-5f49-8fde-9de666fd4990
-- title:
--   Lift: mem rees Ideal
-- statement:
--   The Lift construction uses the mem rees Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealFiltrationSaturated.lean#L223-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealFiltrationSaturated.lean#L223-L227

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_70.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneousStatement
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealFiltrationSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Lift
variable {R : Type} [CommRing R] (I : Ideal R) (N : ℕ)
variable {I N}

theorem GlobalTheory.CompanionTheory.GE.Lift.mem_reesIdeal {L : ℕ → Ideal (MvPolynomial (Fin (N + 1)) R)}
    {hL : ∀ k e, (I.map (C : R →+* MvPolynomial (Fin (N + 1)) R)) ^ k * L e ≤ L (e + k)}
    {p : MvPolynomial (Fin (N + 1)) (reesAlgebra I)} :
    p ∈ reesIdeal L hL ↔ ∀ d, phi I N d p ∈ L d := by sorry
