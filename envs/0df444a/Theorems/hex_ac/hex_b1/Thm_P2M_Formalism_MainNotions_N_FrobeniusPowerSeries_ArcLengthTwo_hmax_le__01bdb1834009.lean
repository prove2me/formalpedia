-- Prove2me | Theorems.hex_ac.hex_b1.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_hmax_le__01bdb1834009
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_hmax_le__01bdb1834009
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:38:59.173009+00:00
-- url     : https://prove2.me/theorems/acb12c74-c980-5467-8809-f1f554233368
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two hmax le  01bdb1834009: P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two hmax le  01bdb1834009
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two hmax le  01bdb1834009 construction uses the P2 M Formalism Main Notions N Frobenius Power Series Arc Length Two hmax le  01bdb1834009 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/HmaxLe.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/HmaxLe.lean#L19-L24

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_a8.hex_e1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_HmaxLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_hmax_le__01bdb1834009 [NeZero n] (Mi hi : ZMod n → ℕ) (j : ZMod n) :
    Mi j + hi j ≤ Formalism.MainNotions.LiftingTheory.Hmax n Mi hi := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«ArcLengthTwo».«hmax_le'» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_hmax_le__01bdb1834009
