-- Prove2me | Theorems.hex_a2.hex_d3.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo__VB_inj_38a46284bace
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo__VB_inj_38a46284bace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:12:36.483744+00:00
-- url     : https://prove2.me/theorems/a2d3c353-acd2-45f9-b2e2-7ef4ee95df68
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two  VB inj 38a46284bace: P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two  VB inj 38a46284bace
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two  VB inj 38a46284bace construction uses the P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two  VB inj 38a46284bace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RepVVSmulA.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RepVVSmulA.lean#L31-L41

import Definitions.hex_66.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThinLetterType
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FilVSep
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_e5.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AcoordSumVecMul
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
import Definitions.hex_4f.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RepVVSmulA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
open scoped TensorProduct
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo__VB_inj_38a46284bace {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V] :
    Function.Injective (φVB PD (LL := LL) (V := V)) := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«ArcLengthTwo».«φVB_inj» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo__VB_inj_38a46284bace
