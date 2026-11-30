-- Prove2me | Theorems.hex_c4.hex_42.Thm_PositivityTheory_HtPt_Gamdel_smul_mem_stdLat
-- name    : PositivityTheory.HtPt.Gamdel.smul_mem_stdLat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:59:59.076861+00:00
-- url     : https://prove2.me/theorems/c4429b38-d992-5828-8020-66509dc4d4b4
-- title:
--   Gamdel: smul mem std Lat
-- statement:
--   The Gamdel construction uses the smul mem std Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Gamdel.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Gamdel.lean#L19-L25

import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_7c.hex_4e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Gamdel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gamdel

theorem PositivityTheory.HtPt.Gamdel.smul_mem_stdLat {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
    (ι : Type) {a : Ω} (ha : a ∈ R) {v : ι → Ω} (hv : v ∈ stdLat R ι) : a • v ∈ stdLat R ι := by sorry
