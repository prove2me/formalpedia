-- Prove2me | Theorems.hex_ba.hex_cc.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta___apply_9422b85c4084
-- name    : P2M_Formalism_MainNotions_LiftingTheory_lifta___apply_9422b85c4084
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:28:29.208975+00:00
-- url     : https://prove2.me/theorems/bacc1f91-af2d-57ae-b114-11e44a44bc0f
-- title:
--   P2 M Formalism Main Notions Lifting Theory lifta   apply 9422b85c4084: P2 M Formalism Main Notions Lifting Theory lifta   apply 9422b85c4084
-- statement:
--   The P2 M Formalism Main Notions Lifting Theory lifta   apply 9422b85c4084 construction uses the P2 M Formalism Main Notions Lifting Theory lifta   apply 9422b85c4084 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L958-L959
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L958-L959

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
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
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem P2M_Formalism_MainNotions_LiftingTheory_lifta___apply_9422b85c4084 (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (c : W.EE) (y : W.DD T) :
    lifta_δ W T c y = c • (W.γ T y - y) := by sorry

alias «Formalism».«MainNotions».«LiftingTheory».«lifta_δ_apply» := P2M_Formalism_MainNotions_LiftingTheory_lifta___apply_9422b85c4084
