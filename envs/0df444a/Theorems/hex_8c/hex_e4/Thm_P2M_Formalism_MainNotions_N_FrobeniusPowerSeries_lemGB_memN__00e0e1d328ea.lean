-- Prove2me | Theorems.hex_8c.hex_e4.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_memN__00e0e1d328ea
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_memN__00e0e1d328ea
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:55:24.810048+00:00
-- url     : https://prove2.me/theorems/8ce45933-1fd9-45aa-aa3b-3ca3eb2ce4b9
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series lem GB mem N  00e0e1d328ea: P2 M Formalism Main Notions N Frobenius Power Series lem GB mem N  00e0e1d328ea
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series lem GB mem N  00e0e1d328ea construction uses the P2 M Formalism Main Notions N Frobenius Power Series lem GB mem N  00e0e1d328ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LemGBInImgIff.lean#L124-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LemGBInImgIff.lean#L124-L125

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_memN__00e0e1d328ea {T : LocLat G Qp LL O} {x : W.DD T} :
    x ∈ W.NΔ T ↔ x ∈ W.N T ∧ ∀ δ ∈ W.DelF, W.γD T δ x = x := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«lemGB_memNΔ» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_memN__00e0e1d328ea
