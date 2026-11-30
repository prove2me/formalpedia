-- Prove2me | Theorems.hex_b6.hex_22.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_filS___400250a2f39d
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_filS___400250a2f39d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:04:22.834669+00:00
-- url     : https://prove2.me/theorems/b62281c9-d90b-5e23-bc03-f0e5845499eb
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two fil S   400250a2f39d: P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two fil S   400250a2f39d
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two fil S   400250a2f39d construction uses the P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two fil S   400250a2f39d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RepVVSmulA.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RepVVSmulA.lean#L85-L91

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

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_filS___400250a2f39d (T : LocLat G Qp LL O) {a c : ZMod n} (hac : c - ((1 : ℕ) : ZMod n) = a) {u : ℤ}
    {x : T.V ⊗[Qp] B} (hx : x ∈ FilS W T a 0 u) : φVB PD (LL := LL) (V := T.V) x ∈ FilS W T c 1 u := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«ArcLengthTwo».«filS_φ» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_filS___400250a2f39d
