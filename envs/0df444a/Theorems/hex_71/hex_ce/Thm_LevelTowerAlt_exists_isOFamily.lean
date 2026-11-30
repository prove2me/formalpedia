-- Prove2me | Theorems.hex_71.hex_ce.Thm_LevelTowerAlt_exists_isOFamily
-- name    : LevelTowerAlt.exists_isOFamily
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:09:13.012926+00:00
-- url     : https://prove2.me/theorems/71ceb494-90b1-595b-b15c-5e511cc2889a
-- title:
--   Level Tower Alt: exists is OFamily
-- statement:
--   The Level Tower Alt construction uses the exists is OFamily property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/OrthogonalFamilyAdaptedBasis.lean#L7-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/OrthogonalFamilyAdaptedBasis.lean#L7-L41

import Definitions.hex_0c.hex_4e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LinearIndependentImg
import Definitions.hex_ce.hex_54.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_OrthogonalFamilyAdaptedBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
open LevelTowerAlt

theorem LevelTowerAlt.exists_isOFamily {E L V : Type} [Field E] [NumberField E] [Field L] [CharZero L] [AddCommGroup V] [Module L V]
    (ρ : 𝓞 E →+* Module.End L V) (I : AddSubgroup V) (hst : ∀ a, ∀ x ∈ I, ρ a x ∈ I) {n : ℕ} (e : Fin n → V)
    (he : AddSubgroup.closure (Set.range e) = I) : ∃ (r : ℕ) (v : Fin r → V), IsOFamily ρ I v := by sorry
