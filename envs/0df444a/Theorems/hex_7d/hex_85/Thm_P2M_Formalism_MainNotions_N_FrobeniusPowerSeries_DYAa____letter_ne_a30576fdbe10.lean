-- Prove2me | Theorems.hex_7d.hex_85.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DYAa____letter_ne_a30576fdbe10
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DYAa____letter_ne_a30576fdbe10
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:35:44.598416+00:00
-- url     : https://prove2.me/theorems/7d858829-9f89-5fd7-8a05-3d8a61a71dea
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series DYAa    letter ne a30576fdbe10: P2 M Formalism Main Notions N Frobenius Power Series DYAa    letter ne a30576fdbe10
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series DYAa    letter ne a30576fdbe10 construction uses the P2 M Formalism Main Notions N Frobenius Power Series DYAa    letter ne a30576fdbe10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/QALetterNe.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/QALetterNe.lean#L31-L40

import Definitions.hex_59.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ImportsAlt
import Definitions.hex_c2.hex_98.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DivAddLogbLeEightMulErrorScale
import Definitions.hex_4f.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TruncatedCoefficientPoly
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
import Definitions.hex_28.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QALetterNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.DYAa
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17 PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
variable {W} [IsDomain O] [FiniteDimensional Qp LL]

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DYAa____letter_ne_a30576fdbe10 (hR : Formalism.MainNotions.N.FrobeniusPowerSeries.GS.RD W) (j : ZMod n) : W.π₀ j ≠ 0 := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«DYAa».«π₀_letter_ne» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DYAa____letter_ne_a30576fdbe10
