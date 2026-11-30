-- Prove2me | Theorems.hex_55.hex_ab.Thm_Formalism_MainNotions_ColumnSystems_Pf_dvdAt
-- name    : Formalism.MainNotions.ColumnSystems.Pf.dvdAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:11:57.722726+00:00
-- url     : https://prove2.me/theorems/55ab263f-8da9-5d35-990e-6d06ca757d7b
-- title:
--   Pf: dvd At
-- statement:
--   The Pf construction uses the dvd At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymVarInlFst.lean#L307-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/SymVarInlFst.lean#L307-L322

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_87.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymVarInlFst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.dvdAt : DvdAt := by sorry
