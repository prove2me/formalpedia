-- Prove2me | Theorems.hex_49.hex_8f.Thm_GlobalTheory_TrueGeo_ValGroup_exists_log
-- name    : GlobalTheory.TrueGeo.ValGroup.exists_log
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:45:56.397672+00:00
-- url     : https://prove2.me/theorems/498f9e4f-5887-5930-8149-407b759a76e3
-- title:
--   Val Group: exists log
-- statement:
--   The Val Group construction uses the exists log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InducedMetricDifferenceLog.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InducedMetricDifferenceLog.lean#L12-L16

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_f3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricDifferenceLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ValGroup

theorem GlobalTheory.TrueGeo.ValGroup.exists_log {K : Type} [Field K] (w : AbsoluteValue K ℝ) (x : K) :
    ∃ a : K, a ≠ 0 ∧ Real.log (w x) = Real.log (w a) := by sorry
