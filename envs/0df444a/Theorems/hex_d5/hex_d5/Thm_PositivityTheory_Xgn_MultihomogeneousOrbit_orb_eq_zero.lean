-- Prove2me | Theorems.hex_d5.hex_d5.Thm_PositivityTheory_Xgn_MultihomogeneousOrbit_orb_eq_zero
-- name    : PositivityTheory.Xgn.MultihomogeneousOrbit.orb_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:57:48.10024+00:00
-- url     : https://prove2.me/theorems/d5d58b21-7ba1-5180-9bba-1ca7d0711b7b
-- title:
--   Multihomogeneous Orbit: orb eq zero
-- statement:
--   The Multihomogeneous Orbit construction uses the orb eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/RelevantPrimeOrbitClosure.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/RelevantPrimeOrbitClosure.lean#L46-L54

import Mathlib
import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_8f.hex_9a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_RelevantPrimeOrbitClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MultihomogeneousOrbit
open GroundTheory.Heights₂.Heights.NumbersDVR
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}

theorem PositivityTheory.Xgn.MultihomogeneousOrbit.orb_eq_zero (z : (Σ k, ι k) → ℂ) (s : MvPolynomial (Σ k, ι k) ℤ)
    (h : ∀ a : K → ℕ, eval z (MvPolynomial.map (Int.castRingHom ℂ)
      (weightedHomogeneousComponent (blockWeight ι) a s)) = 0) : orb z s = 0 := by sorry
