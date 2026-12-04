-- Prove2me | Theorems.hex_b9.hex_01.Thm_Formalism_MainNotions_Inhab_idxDefs_zero
-- name    : Formalism.MainNotions.Inhab.idxDefs_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T12:29:28.927352+00:00
-- url     : https://prove2.me/theorems/b901833d-eb03-563c-9786-237634075180
-- title:
--   Inhab: idx Defs zero
-- statement:
--   The Inhab construction uses the idx Defs zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNew.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNew.lean#L13-L16

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Definitions.hex_f5.hex_71.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNch
import Definitions.hex_67.hex_87.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped TensorProduct

theorem Formalism.MainNotions.Inhab.idxDefs_zero (D : D7) (X : DivX D) [∀ j, Subsingleton (X.MjH j).V] [∀ μ j, Subsingleton (D.what₂.MtL μ j)]
    (hI : ∀ μ j w, D.what₂.Ij μ j w = 0) (hj : ∀ μ j w, D.what₂.jw μ j w = 0) : IdxDefs D X := by sorry
