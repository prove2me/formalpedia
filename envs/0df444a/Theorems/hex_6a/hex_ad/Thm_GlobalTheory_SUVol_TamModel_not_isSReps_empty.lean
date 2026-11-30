-- Prove2me | Theorems.hex_6a.hex_ad.Thm_GlobalTheory_SUVol_TamModel_not_isSReps_empty
-- name    : GlobalTheory.SUVol.TamModel.not_isSReps_empty
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:01:45.470133+00:00
-- url     : https://prove2.me/theorems/6aad186b-e5e4-5552-a056-dbb6d6442097
-- title:
--   Tam Model: not is SReps empty
-- statement:
--   The Tam Model construction uses the not is SReps empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/NotIsSRepsEmpty.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/NotIsSRepsEmpty.lean#L56-L59

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_39.hex_b7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PosOfTorusNoLe
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
import Definitions.hex_2a.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.TamModel
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.UCls.Model GlobalTheory.SUVol
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Up.Definite
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.SUVol.TamModel.not_isSReps_empty (G : Matrix (Fin r) (Fin r) E) (L : Set (Fin r → E)) (M : ℕ)
    (s : Empty → Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)) : ¬ IsSReps G L M s := by sorry
