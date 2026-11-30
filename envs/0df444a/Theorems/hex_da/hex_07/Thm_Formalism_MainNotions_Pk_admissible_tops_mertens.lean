-- Prove2me | Theorems.hex_da.hex_07.Thm_Formalism_MainNotions_Pk_admissible_tops_mertens
-- name    : Formalism.MainNotions.Pk.admissible_tops_mertens
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:39:50.735129+00:00
-- url     : https://prove2.me/theorems/da070419-ac6d-57c7-a9e9-4a9d75c75d68
-- title:
--   Pk: admissible tops mertens
-- statement:
--   The Pk construction uses the admissible tops mertens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/AdmissibleTopsMertens.lean#L73-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/AdmissibleTopsMertens.lean#L73-L142

import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Definitions.hex_be.hex_4b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSa
import Definitions.hex_91.hex_32.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSb
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_f8.hex_cf.Def_Formalism_SharpRestriction_SmoothDesignExistence_AdmissibleTopsMertens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions

theorem Formalism.MainNotions.Pk.admissible_tops_mertens {eps : ℝ} (Fm : FamP eps) (h : TopsF Fm) : G.Adm2F Fm := by sorry
