-- Prove2me | Theorems.hex_aa.hex_bd.Thm_GlobalTheory_ThLoc_algTAll
-- name    : GlobalTheory.ThLoc.algTAll
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:48:37.421045+00:00
-- url     : https://prove2.me/theorems/aabd1c7d-96bb-5e7e-a5aa-e65aa72d93b8
-- title:
--   Th Loc: alg TAll
-- statement:
--   The Th Loc construction uses the alg TAll property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgTAll.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgTAll.lean#L6-L6

import Mathlib
import Definitions.hex_e0.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_AlgTAll
import Definitions.hex_83.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgTAll
import Theorems.hex_72.hex_d3.Thm_GlobalTheory_ThLoc_Alg_algTAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThLoc

theorem GlobalTheory.ThLoc.algTAll : Formalism.L2.KerInert.AlgTAll := by sorry
