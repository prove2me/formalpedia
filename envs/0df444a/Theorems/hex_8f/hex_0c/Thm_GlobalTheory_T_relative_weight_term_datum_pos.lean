-- Prove2me | Theorems.hex_8f.hex_0c.Thm_GlobalTheory_T_relative_weight_term_datum_pos
-- name    : GlobalTheory.T.relative_weight_term_datum_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:34:48.093948+00:00
-- url     : https://prove2.me/theorems/8f0cd1ac-7c37-5cb3-b9b8-bbef8c931f7f
-- title:
--   T: relative weight term datum pos
-- statement:
--   The T construction uses the relative weight term datum pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RelativeWeightTermDatumPosStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RelativeWeightTermDatumPosStatement.lean#L10-L11

import Mathlib
import Definitions.hex_18.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeWeightTermDatumPos
import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_85.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeWeightTermDatumPosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relative_weight_term_datum_pos : ∀ (D : D7) (Z : LocDat D) (p : PlF D) (P : LocNG.FPair (locH Z p) D.R.rS), P.RelG (LocNG.theta (Z.M p)) → ∀ d0 d : LocNG.Datum P, (∃ t, LocNG.IsTermOver P d0 t) → (∃ t, LocNG.IsTermOver P d t) → 0 < LocNG.Datum.wt d0 d := by sorry
