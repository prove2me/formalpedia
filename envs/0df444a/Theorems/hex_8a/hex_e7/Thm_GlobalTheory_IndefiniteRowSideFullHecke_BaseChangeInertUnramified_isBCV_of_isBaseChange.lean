-- Prove2me | Theorems.hex_8a.hex_e7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BaseChangeInertUnramified_isBCV_of_isBaseChange
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified.isBCV_of_isBaseChange
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:39:27.037309+00:00
-- url     : https://prove2.me/theorems/8ae775c5-6406-51b6-bcc8-fbb32226ca05
-- title:
--   Base Change Inert Unramified: is BCV of is Base Change
-- statement:
--   The Base Change Inert Unramified construction uses the is BCV of is Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BaseChangeInertUnramified.lean#L84-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BaseChangeInertUnramified.lean#L84-L97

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified.isBCV_of_isBaseChange {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
    (B : NBC A) (i : N.Loc) (Q : A.AV i) (P : List (Part A.CG))
    (h : IsBaseChange B (N.j i) (B.embAV i Q) P) : IsBCV N A i Q P := by sorry
