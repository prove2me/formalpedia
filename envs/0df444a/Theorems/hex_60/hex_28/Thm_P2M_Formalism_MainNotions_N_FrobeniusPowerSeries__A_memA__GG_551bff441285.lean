-- Prove2me | Theorems.hex_60.hex_28.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries__A_memA__GG_551bff441285
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries__A_memA__GG_551bff441285
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:06:01.099156+00:00
-- url     : https://prove2.me/theorems/6028dfde-7b7d-5302-9cc6-a4765d8c1a20
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series  A mem A  GG 551bff441285: P2 M Formalism Main Notions N Frobenius Power Series  A mem A  GG 551bff441285
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series  A mem A  GG 551bff441285 construction uses the P2 M Formalism Main Notions N Frobenius Power Series  A mem A  GG 551bff441285 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/StepOneGG.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/StepOneGG.lean#L29-L32

import Definitions.hex_38.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AevalDopMap
import Definitions.hex_00.hex_b8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoefStep
import Definitions.hex_c9.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_StepOneGG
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
variable [FiniteDimensional Qp LL]
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries__A_memA__GG_551bff441285 {a : LetA O n} (ha : a ∈ W.AΔ) : W.γA W.gam a ∈ W.AΔ := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«γA_memAΔ_GG» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries__A_memA__GG_551bff441285
