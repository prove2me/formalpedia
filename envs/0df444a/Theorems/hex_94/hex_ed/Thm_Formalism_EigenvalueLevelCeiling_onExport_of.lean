-- Prove2me | Theorems.hex_94.hex_ed.Thm_Formalism_EigenvalueLevelCeiling_onExport_of
-- name    : Formalism.EigenvalueLevelCeiling.onExport_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:33:40.812373+00:00
-- url     : https://prove2.me/theorems/94ed98d8-db62-4118-9aa5-947559f0e101
-- title:
--   Eigenvalue Level Ceiling: on Export of
-- statement:
--   The Eigenvalue Level Ceiling construction uses the on Export of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MirabolicMackeyTheory/MirabolicMackeyProofs/OnExport.lean#L11-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MirabolicMackeyTheory/MirabolicMackeyProofs/OnExport.lean#L11-L103

import Mathlib
import Definitions.hex_c8.hex_cb.Def_Formalism_MirabolicMackeyTheory_StatementT
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_85.hex_e6.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_OnExport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism Formalism.EigenvalueLevelCeiling
open Formalism.DivisionValues

theorem Formalism.EigenvalueLevelCeiling.onExport_of (hR : RamBasic) : OnExport := by sorry
