-- Prove2me | Theorems.hex_ca.hex_8a.Thm_GlobalTheory_CompanionTheory_GE_Lift_phi_lift
-- name    : GlobalTheory.CompanionTheory.GE.Lift.phi_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:13:05.640874+00:00
-- url     : https://prove2.me/theorems/ca8a38ab-0dab-515a-9e58-b21a47c51913
-- title:
--   Lift: phi lift
-- statement:
--   The Lift construction uses the phi lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealFiltrationSaturated.lean#L129-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealFiltrationSaturated.lean#L129-L138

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

theorem GlobalTheory.CompanionTheory.GE.Lift.phi_lift {d : ℕ} {t : MvPolynomial (Fin (N + 1)) R}
    {τ : MvPolynomial (Fin (N + 1)) (reesAlgebra I)}
    (h : ∀ s, ((coeff s τ : reesAlgebra I) : Polynomial R) = Polynomial.monomial d (coeff s t))
    (d' : ℕ) : phi I N d' τ = if d' = d then t else 0 := by sorry
