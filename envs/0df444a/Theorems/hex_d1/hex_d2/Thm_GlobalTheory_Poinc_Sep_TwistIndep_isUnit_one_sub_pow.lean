-- Prove2me | Theorems.hex_d1.hex_d2.Thm_GlobalTheory_Poinc_Sep_TwistIndep_isUnit_one_sub_pow
-- name    : GlobalTheory.Poinc.Sep.TwistIndep.isUnit_one_sub_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T03:12:33.93556+00:00
-- url     : https://prove2.me/theorems/d1d2cea0-9bbf-5d47-ae3e-d103139e7a65
-- title:
--   Twist Indep: is Unit one sub pow
-- statement:
--   The Twist Indep construction uses the is Unit one sub pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaSumZetaExponentIndependentMember.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaSumZetaExponentIndependentMember.lean#L23-L35

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_71.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSumExponentsAffineTwoMembersStatement
import Definitions.hex_ad.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTermsDividingLabelGroupMemberStatement
import Definitions.hex_f9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistWeightWellDefinedOnLatticeClassStatement
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaSumZetaPowerResidueDividingLabelStatement
import Definitions.hex_81.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegMemDividingLabelsThetaModelPointStatement
import Definitions.hex_55.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaSumZetaExponentIndependentMember
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.TwistIndep

theorem GlobalTheory.Poinc.Sep.TwistIndep.isUnit_one_sub_pow {o : Type} [CommRing o] [IsDomain o] {ζ : o} {M : ℕ} (hζ : IsPrimitiveRoot ζ M)
    (hM : IsUnit (M : o)) {d : ℕ} (hd : ζ ^ d ≠ 1) : IsUnit (1 - ζ ^ d) := by sorry
