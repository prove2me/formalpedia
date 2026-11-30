-- Prove2me | Theorems.hex_4c.hex_2b.Thm_PositivityTheory_Xgn_HomogeneousComponentProduct_comp_mul
-- name    : PositivityTheory.Xgn.HomogeneousComponentProduct.comp_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:58:31.398635+00:00
-- url     : https://prove2.me/theorems/4c2b667f-27b1-5ddf-bacf-79d1ada82f44
-- title:
--   Homogeneous Component Product: comp mul
-- statement:
--   The Homogeneous Component Product construction uses the comp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/HomogeneousPairComponent.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/HomogeneousPairComponent.lean#L11-L25

import Mathlib
import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_e0.hex_ae.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HomogeneousPairComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HomogeneousComponentProduct

theorem PositivityTheory.Xgn.HomogeneousComponentProduct.comp_mul {σ M R : Type*} [CommRing R] [AddCancelCommMonoid M] (w : σ → M)
    (g : MvPolynomial σ R) (bg : M) (hg : IsWeightedHomogeneous w g bg) (b : M)
    (s : MvPolynomial σ R) :
    weightedHomogeneousComponent w (b + bg) (s * g) = weightedHomogeneousComponent w b s * g := by sorry
