-- Prove2me | Theorems.hex_65.hex_73.Thm_GlobalTheory_Published_KernelFiniteFlatSt_kTriv_of_generic
-- name    : GlobalTheory.Published.KernelFiniteFlatSt.kTriv_of_generic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:08:49.807702+00:00
-- url     : https://prove2.me/theorems/6573b7c2-c0a6-4bab-a1d8-db58507bfff8
-- title:
--   Kernel Finite Flat St: k Triv of generic
-- statement:
--   The Kernel Finite Flat St construction uses the k Triv of generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/RelativeAmpleness/RelAmpleAndKTrivIff.lean#L170-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/RelativeAmpleness/RelAmpleAndKTrivIff.lean#L170-L202

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory
open GlobalTheory.Published

theorem GlobalTheory.Published.KernelFiniteFlatSt.kTriv_of_generic (hK : KernelFiniteFlatSt) {V K : Type} [CommRing V] [IsDomain V]
    [IsNoetherianRing V] [Field K] [Algebra V K] [IsFractionRing V K] {A : Over (Sp V)} [GrpObj A]
    (hA : IsAbelianScheme A) {L : LB A.left} (hL : L.IsLB) (ha : Out.RelAmple A L) {A' : Over (Sp K)} [GrpObj A']
    {φ : A'.left ⟶ A.left} (h : IsGrpPullback A' A (spMap (algebraMap V K)) φ) {L' : LB A'.left} (hL' : L'.IsLB)
    (hw : LBIso L' (L.pull φ)) (hk : Out.KTriv A' L') : Out.KTriv A L := by sorry
