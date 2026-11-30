-- Prove2me | Theorems.hex_6d.hex_7e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthFourFirst_letE_idem
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthFourFirst.letE_idem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:13:43.208744+00:00
-- url     : https://prove2.me/theorems/6d7ea968-ed1a-5293-8913-36db24cff261
-- title:
--   Arc Length Four First: let E idem
-- statement:
--   The Arc Length Four First construction uses the let E idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsExponentLeLiftsAtArcOf.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsExponentLeLiftsAtArcOf.lean#L37-L41

import Definitions.hex_4a.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthFourDenominator
import Definitions.hex_91.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_HmaxLeAlt
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
import Definitions.hex_5a.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThickLetterType
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_cc.hex_9e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsExponentLeLiftsAtArcOf
import Theorems.hex_fb.hex_92.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_letE_idem
import Theorems.hex_d0.hex_e8.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesD_letE_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthFourFirst
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17 Formalism.MainNotions.N.FrobeniusPowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthFourFirst.letE_idem (c : ZMod n) : (letE c : LetA O n) * letE c = letE c := by sorry
