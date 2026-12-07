-- Prove2me | Theorems.hex_9b.hex_70.Thm_TwistAwayFromPlace_GlobalTheory_CompanionTheory_Twist_away_k
-- name    : TwistAwayFromPlace.GlobalTheory.CompanionTheory.Twist.away_k
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:52.253721+00:00
-- url     : https://prove2.me/theorems/9b70f3d3-f8bd-5913-b78a-2309d80e6ed6
-- title:
--   Twist: away k
-- statement:
--   The Twist construction uses the away k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwayFromPlacesBound.lean#L23-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwayFromPlacesBound.lean#L23-L51

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayFromPlacesBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TwistAwayFromPlace
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.DivisionValues (vw lw)
open GlobalTheory.SumSize
open TwistAwayFromPlace.GlobalTheory TwistAwayFromPlace.GlobalTheory.CompanionTheory TwistAwayFromPlace.GlobalTheory.CompanionTheory.Twist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.Host

theorem TwistAwayFromPlace.GlobalTheory.CompanionTheory.Twist.away_k : GlobalTheory.FunPr.Hypotheses₂ → AwayK := by sorry
