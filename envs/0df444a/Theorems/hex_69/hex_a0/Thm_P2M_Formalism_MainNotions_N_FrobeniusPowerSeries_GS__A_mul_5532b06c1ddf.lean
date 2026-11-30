-- Prove2me | Theorems.hex_69.hex_a0.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_mul_5532b06c1ddf
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_mul_5532b06c1ddf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:39:06.277208+00:00
-- url     : https://prove2.me/theorems/69a0a90d-06c3-5cbb-8776-db9a6c5c92d2
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series GS  A mul 5532b06c1ddf: P2 M Formalism Main Notions N Frobenius Power Series GS  A mul 5532b06c1ddf
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series GS  A mul 5532b06c1ddf construction uses the P2 M Formalism Main Notions N Frobenius Power Series GS  A mul 5532b06c1ddf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/GammaPi0EqPi0MulUnit.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/GammaPi0EqPi0MulUnit.lean#L23-L26

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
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
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_mul_5532b06c1ddf (g h : W.Gam) (a : LetA O n) : W.γA (g * h) a = W.γA g (W.γA h a) := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«GS».«γA_mul» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_mul_5532b06c1ddf
