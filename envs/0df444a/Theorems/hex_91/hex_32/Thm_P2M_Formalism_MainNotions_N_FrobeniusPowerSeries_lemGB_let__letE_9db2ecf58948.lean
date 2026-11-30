-- Prove2me | Theorems.hex_91.hex_32.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_let__letE_9db2ecf58948
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_let__letE_9db2ecf58948
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:11:00.394799+00:00
-- url     : https://prove2.me/theorems/9132d5e5-a524-4d52-96bd-ea5c930d2ffd
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series lem GB let  let E 9db2ecf58948: P2 M Formalism Main Notions N Frobenius Power Series lem GB let  let E 9db2ecf58948
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series lem GB let  let E 9db2ecf58948 construction uses the P2 M Formalism Main Notions N Frobenius Power Series lem GB let  let E 9db2ecf58948 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LemGBInImgIff.lean#L222-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LemGBInImgIff.lean#L222-L228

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

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_let__letE_9db2ecf58948 (g₀ : PowerSeries O →ₐ[O] PowerSeries O) (i : ZMod n) :
    letγ g₀ (letE i : LetA O n) = letE i := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«lemGB_letγ_letE» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_let__letE_9db2ecf58948
