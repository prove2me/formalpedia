-- Prove2me | Theorems.hex_62.hex_3f.Thm_P2M_GlobalTheory_T_np_of_finrank_two__060eb97f2bc3
-- name    : P2M_GlobalTheory_T_np_of_finrank_two__060eb97f2bc3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:16:54.621656+00:00
-- url     : https://prove2.me/theorems/623f4ae2-e24a-4b8d-b4a7-1a1eb9523dbc
-- title:
--   P2 M Global Theory T np of finrank two  060eb97f2bc3: P2 M Global Theory T np of finrank two  060eb97f2bc3
-- statement:
--   The P2 M Global Theory T np of finrank two  060eb97f2bc3 construction uses the P2 M Global Theory T np of finrank two  060eb97f2bc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfFinrankTwoStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfFinrankTwoStatement.lean#L7-L8

import Mathlib
import Definitions.hex_84.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfFinrankTwo
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_5d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfFinrankTwoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_np_of_finrank_two__060eb97f2bc3 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], Module.finrank F E = 2 → NP F E := by sorry

alias «GlobalTheory».«T».«np_of_finrank_two'» := P2M_GlobalTheory_T_np_of_finrank_two__060eb97f2bc3
