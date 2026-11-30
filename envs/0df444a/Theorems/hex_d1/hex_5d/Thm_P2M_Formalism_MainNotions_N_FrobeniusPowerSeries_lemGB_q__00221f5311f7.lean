-- Prove2me | Theorems.hex_d1.hex_5d.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_q__00221f5311f7
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_q__00221f5311f7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:00:44.908638+00:00
-- url     : https://prove2.me/theorems/d15dbf75-0407-4bf4-b32c-239c3997af87
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series lem GB q  00221f5311f7: P2 M Formalism Main Notions N Frobenius Power Series lem GB q  00221f5311f7
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series lem GB q  00221f5311f7 construction uses the P2 M Formalism Main Notions N Frobenius Power Series lem GB q  00221f5311f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LemGBInImgIff.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LemGBInImgIff.lean#L25-L32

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

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_q__00221f5311f7 :
    ∃ w : PowerSeries O, W.q₀ = PowerSeries.X ^ (PD.p - 1) + ((PD.p : ℕ) : PowerSeries O) * w := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«lemGB_q₀» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_q__00221f5311f7
