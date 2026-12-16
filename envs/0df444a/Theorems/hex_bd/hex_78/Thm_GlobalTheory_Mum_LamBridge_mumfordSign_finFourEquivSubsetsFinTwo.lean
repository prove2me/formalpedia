-- Prove2me | Theorems.hex_bd.hex_78.Thm_GlobalTheory_Mum_LamBridge_mumfordSign_finFourEquivSubsetsFinTwo
-- name    : GlobalTheory.Mum.LamBridge.mumfordSign_finFourEquivSubsetsFinTwo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:17:58.160468+00:00
-- url     : https://prove2.me/theorems/bd78fe7c-47bd-5ab2-9818-f0f775cb00ba
-- title:
--   Lam Bridge: mumford Sign fin Four Equiv Subsets Fin Two
-- statement:
--   The Lam Bridge construction uses the mumford Sign fin Four Equiv Subsets Fin Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorMumfordBundleIsoOfGenerator.lean#L83-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorMumfordBundleIsoOfGenerator.lean#L83-L84

import Mathlib
import Definitions.hex_ab.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveValueOfRingElementPsiRelation
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_c8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinCombPullbackTransportIsoWithValues
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftCompPartialSumPair
import Definitions.hex_f8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorMumfordBundleIsoOfGenerator
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.PolDeg GlobalTheory.CechPic
open GlobalTheory.Mum.PowData
open GlobalTheory.Mum.Two
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.LamBridge

theorem GlobalTheory.Mum.LamBridge.mumfordSign_finFourEquivSubsetsFinTwo (k : Fin 4) : Oε k = (-1) ^ (2 - (e4 k).down.card) := by sorry
