-- Prove2me | Theorems.hex_70.hex_80.Thm_GlobalTheory_TChart_FromEx_isGen_wLam
-- name    : GlobalTheory.TChart.FromEx.isGen_wLam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:36:54.773279+00:00
-- url     : https://prove2.me/theorems/708032ee-aaf7-521a-b3c1-854885bf75a0
-- title:
--   From Ex: is Gen w Lam
-- statement:
--   The From Ex construction uses the is Gen w Lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDataFrom.lean#L310-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDataFrom.lean#L310-L311

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_38.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautBaseChangeTripleLiftLeft
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinesPolarisedDataBaseChangeSymmetric
import Definitions.hex_38.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDataFrom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TChart GlobalTheory.TChart.FromEx
variable {o W V : Type} [CommRing o] [CommRing W] [IsLocalRing W] [CommRing V] [IsDomain V] (T : TautBase o W)
  (iw : W →+* V)

theorem GlobalTheory.TChart.FromEx.isGen_wLam : (wLam T iw).IsGen := by sorry
