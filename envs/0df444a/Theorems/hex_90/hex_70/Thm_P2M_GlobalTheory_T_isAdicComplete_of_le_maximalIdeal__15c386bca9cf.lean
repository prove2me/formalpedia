-- Prove2me | Theorems.hex_90.hex_70.Thm_P2M_GlobalTheory_T_isAdicComplete_of_le_maximalIdeal__15c386bca9cf
-- name    : P2M_GlobalTheory_T_isAdicComplete_of_le_maximalIdeal__15c386bca9cf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:33:59.583301+00:00
-- url     : https://prove2.me/theorems/90700349-effd-472d-8a9f-5ef5453b60ed
-- title:
--   P2 M Global Theory T is Adic Complete of le maximal Ideal  15c386bca9cf: P2 M Global Theory T is Adic Complete of le maximal Ideal  15c386bca9cf
-- statement:
--   The P2 M Global Theory T is Adic Complete of le maximal Ideal  15c386bca9cf construction uses the P2 M Global Theory T is Adic Complete of le maximal Ideal  15c386bca9cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteOfLeMaximalIdealStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAdicCompleteOfLeMaximalIdealStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteOfLeMaximalIdeal
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_5c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteOfLeMaximalIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isAdicComplete_of_le_maximalIdeal__15c386bca9cf : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R], IsAdicComplete (maximalIdeal R) R → ∀ (I : Ideal R), I ≤ maximalIdeal R → IsAdicComplete I R := by sorry

alias «GlobalTheory».«T».«isAdicComplete_of_le_maximalIdeal'» := P2M_GlobalTheory_T_isAdicComplete_of_le_maximalIdeal__15c386bca9cf
