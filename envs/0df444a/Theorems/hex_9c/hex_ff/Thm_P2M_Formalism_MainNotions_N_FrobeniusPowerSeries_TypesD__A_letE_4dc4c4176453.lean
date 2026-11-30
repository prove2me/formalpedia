-- Prove2me | Theorems.hex_9c.hex_ff.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesD__A_letE_4dc4c4176453
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesD__A_letE_4dc4c4176453
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:19:24.314458+00:00
-- url     : https://prove2.me/theorems/9cffe166-af19-4bcb-a81c-3db7bf9b4712
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Types D  A let E 4dc4c4176453: P2 M Formalism Main Notions N Frobenius Power Series Types D  A let E 4dc4c4176453
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Types D  A let E 4dc4c4176453 construction uses the P2 M Formalism Main Notions N Frobenius Power Series Types D  A let E 4dc4c4176453 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/CmpDSmulLetter.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/CmpDSmulLetter.lean#L46-L54

import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
variable (W : LocWach PD LL O v n) (A : ArcP n) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (c : ZMod n) {d : ℕ} (b : Fin d → W.DD T₂) (sol : Fin d → ℕ → Fin d → LL) (k₀ : Fin d)
open Formalism.MainNotions.N.FrobeniusPowerSeries.TypesD
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesD__A_letE_4dc4c4176453 (i : ZMod n) : W.φA (letE (O := O) i) = letE (i + 1) := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«TypesD».«φA_letE» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesD__A_letE_4dc4c4176453
