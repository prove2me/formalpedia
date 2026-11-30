-- Prove2me | Theorems.hex_d0.hex_5e.Thm_P2M_Formalism_MainNotions_LiftingTheory_wmap__A_letE_5f789c8b3736
-- name    : P2M_Formalism_MainNotions_LiftingTheory_wmap__A_letE_5f789c8b3736
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:14:41.620618+00:00
-- url     : https://prove2.me/theorems/d05ed128-1190-59a0-846c-034b9ea03859
-- title:
--   P2 M Formalism Main Notions Lifting Theory wmap  A let E 5f789c8b3736: P2 M Formalism Main Notions Lifting Theory wmap  A let E 5f789c8b3736
-- statement:
--   The P2 M Formalism Main Notions Lifting Theory wmap  A let E 5f789c8b3736 construction uses the P2 M Formalism Main Notions Lifting Theory wmap  A let E 5f789c8b3736 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L3264-L3271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L3264-L3271

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_82.hex_81.Thm_Formalism_RepresentationBoundsCohomology_N2_descent_cost_all
import Theorems.hex_b5.hex_d0.Thm_Formalism_RepresentationBoundsCohomology_N2_dual_w_by_letters
import Theorems.hex_c5.hex_24.Thm_Formalism_RepresentationBoundsCohomology_N2_dual_w_by_letters_extended
import Theorems.hex_54.hex_70.Thm_Formalism_RepresentationBoundsCohomology_N2_lagrange_and_w_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.RepresentationBoundsCohomology.N2 (GBase GPair IsGen Letters lagrange_and_w_all descent_cost_all dual_w_by_letters dual_w_by_letters_extended cost cW)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem P2M_Formalism_MainNotions_LiftingTheory_wmap__A_letE_5f789c8b3736 (W : LocWach PD LL O v n) (i : ZMod n) :
    W.φA (letE (i - 1)) = letE i := by sorry

alias «Formalism».«MainNotions».«LiftingTheory».«wmap_φA_letE» := P2M_Formalism_MainNotions_LiftingTheory_wmap__A_letE_5f789c8b3736
