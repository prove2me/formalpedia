-- Prove2me | Theorems.hex_50.hex_f6.Thm_Formalism_MainNotions_N_Ln17_logb_le_Sg
-- name    : Formalism.MainNotions.N.Ln17.logb_le_Sg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:37:51.871334+00:00
-- url     : https://prove2.me/theorems/50f60f91-0f86-4f77-9062-7a0a184b2fc9
-- title:
--   Ln17: logb le Sg
-- statement:
--   The Ln17 construction uses the logb le Sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LogbHBNonneg.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LogbHBNonneg.lean#L88-L93

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_3c.hex_a8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcPropositionAlternative
import Definitions.hex_5a.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThickLetterType
import Definitions.hex_cd.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcSetupTheorem
import Definitions.hex_22.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthBoundTheorem
import Definitions.hex_64.hex_4a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CocycleClassesExponent
import Definitions.hex_83.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SumPadicValIntWindowLe
import Definitions.hex_f3.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLenLeOneOfNoThick
import Definitions.hex_65.hex_a1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_JumpsOfSurjectiveLatticeMap
import Definitions.hex_33.hex_f7.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsAdicCompleteOfIdealPowLe
import Definitions.hex_65.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcStructuresThreeHold
import Definitions.hex_f1.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbHBNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Module
open Formalism.MainNotions.N.FrobeniusPowerSeries (LiftsAt InFF InLpp)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}

theorem Formalism.MainNotions.N.Ln17.logb_le_Sg {n : ℕ} (l b w S η : ℕ) (size : ZMod n → ℕ) :
    3 * Real.logb l (2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ)) + 3 ≤ 3 * Sg l b w S η size := by sorry
