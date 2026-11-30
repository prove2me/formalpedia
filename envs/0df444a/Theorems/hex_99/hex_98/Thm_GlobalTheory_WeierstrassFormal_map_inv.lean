-- Prove2me | Theorems.hex_99.hex_98.Thm_GlobalTheory_WeierstrassFormal_map_inv
-- name    : GlobalTheory.WeierstrassFormal.map_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:10:17.791002+00:00
-- url     : https://prove2.me/theorems/9998dc83-2be9-5a1d-8c6c-ea1b07e8fca9
-- title:
--   Weierstrass Formal: map inv
-- statement:
--   The Weierstrass Formal construction uses the map inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/InvariantDifferentialMulEqDerivX.lean#L60-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/InvariantDifferentialMulEqDerivX.lean#L60-L60

import Mathlib
import Definitions.hex_c5.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FglInvariant
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_76.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddXYZOrChordXYZOrOriginXYZNeZero
import Definitions.hex_83.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_InvariantDifferentialMulEqDerivX
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.Th1.A ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
universe u v
open GlobalTheory GlobalTheory.WeierstrassFormal
open PowerSeries
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (W : WeierstrassCurve R)
variable (φ : R →+* S)

theorem GlobalTheory.WeierstrassFormal.map_inv : PowerSeries.map φ (iSer W) = iSer (W.map φ) := by sorry
