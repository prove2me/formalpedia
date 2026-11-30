-- Prove2me | Theorems.hex_cd.hex_97.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BaseChangeInertUnramified_atRecord_iff_guarded
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified.atRecord_iff_guarded
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:06:26.917914+00:00
-- url     : https://prove2.me/theorems/cd970f37-aa03-58f4-9fb5-c9eb8c90987e
-- title:
--   Base Change Inert Unramified: at Record iff guarded
-- statement:
--   The Base Change Inert Unramified construction uses the at Record iff guarded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BaseChangeInertUnramified.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BaseChangeInertUnramified.lean#L68-L70

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N

theorem GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified.atRecord_iff_guarded (D : D7) (h : ∀ j, 1 ≤ j → j ≤ D.R.m → Standing D j) :
    AtRecord D ↔ AtRecordGuarded D := by sorry
