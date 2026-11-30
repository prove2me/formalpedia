-- Prove2me | Theorems.hex_a4.hex_68.Thm_P2M_GlobalTheory_WachHeightTest___one_add_fda64cdd8a9f
-- name    : P2M_GlobalTheory_WachHeightTest___one_add_fda64cdd8a9f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T14:02:42.914861+00:00
-- url     : https://prove2.me/theorems/a46887c0-295f-5c14-9e5b-1127b0e26be8
-- title:
--   P2 M Global Theory Wach Height Test   one add fda64cdd8a9f: P2 M Global Theory Wach Height Test   one add fda64cdd8a9f
-- statement:
--   The P2 M Global Theory Wach Height Test   one add fda64cdd8a9f construction uses the P2 M Global Theory Wach Height Test   one add fda64cdd8a9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/CriterionWithoutRoot.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/CriterionWithoutRoot.lean#L31-L36

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CriterionWithoutRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachHeightTest
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.DeltaInvariantLattices PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_GlobalTheory_WachHeightTest___one_add_fda64cdd8a9f : W.φA (1 + letπ) = (1 + (letπ : LetA O n)) ^ PD.p := by sorry

alias «GlobalTheory».«WachHeightTest».«φ_one_add» := P2M_GlobalTheory_WachHeightTest___one_add_fda64cdd8a9f
