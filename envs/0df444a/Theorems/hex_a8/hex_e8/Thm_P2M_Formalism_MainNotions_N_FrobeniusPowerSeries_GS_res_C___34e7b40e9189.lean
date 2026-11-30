-- Prove2me | Theorems.hex_a8.hex_e8.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_res_C___34e7b40e9189
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_res_C___34e7b40e9189
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:04:31.736184+00:00
-- url     : https://prove2.me/theorems/a8e8d83b-4186-5c1d-810b-6a347002de29
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series GS res C   34e7b40e9189: P2 M Formalism Main Notions N Frobenius Power Series GS res C   34e7b40e9189
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series GS res C   34e7b40e9189 construction uses the P2 M Formalism Main Notions N Frobenius Power Series GS res C   34e7b40e9189 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RingDataOfCaseAOfP9.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RingDataOfCaseAOfP9.lean#L50-L54

import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.GS
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable {W : LocWach PD LL O v n} [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_res_C___34e7b40e9189 {ϖ : O} (hϖ : Irreducible ϖ) : (C ϖ : PowerSeries O).map (IsLocalRing.residue O) = 0 := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«GS».«res_C_ϖ» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_res_C___34e7b40e9189
