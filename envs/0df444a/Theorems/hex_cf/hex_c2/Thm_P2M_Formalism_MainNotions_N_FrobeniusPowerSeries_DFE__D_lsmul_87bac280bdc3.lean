-- Prove2me | Theorems.hex_cf.hex_c2.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFE__D_lsmul_87bac280bdc3
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFE__D_lsmul_87bac280bdc3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:04:30.93815+00:00
-- url     : https://prove2.me/theorems/cfc28ce9-efe5-57c4-b585-01f6a1eaabf0
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series DFE  D lsmul 87bac280bdc3: P2 M Formalism Main Notions N Frobenius Power Series DFE  D lsmul 87bac280bdc3
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series DFE  D lsmul 87bac280bdc3 construction uses the P2 M Formalism Main Notions N Frobenius Power Series DFE  D lsmul 87bac280bdc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ArcLengthThreeRepresentationOf.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ArcLengthThreeRepresentationOf.lean#L49-L51

import Mathlib
import Definitions.hex_35.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AlgebraMapMemInvariants
import Definitions.hex_4e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_PpLeHLD
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_73.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthThreeRepresentationOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.DFE
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL] (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFE__D_lsmul_87bac280bdc3 (T : LocLat G Qp LL O) (k : ℕ) (x : W.DD T) :
    W.φD T (lA W ^ k • x) = lA W ^ k • W.φD T x := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«DFE».«φD_lsmul» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFE__D_lsmul_87bac280bdc3
