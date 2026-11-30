-- Prove2me | Theorems.hex_63.hex_72.Thm_GlobalTheory_EZ_dD_succ_eq_objD
-- name    : GlobalTheory.EZ.dD_succ_eq_objD
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:46:50.723242+00:00
-- url     : https://prove2.me/theorems/6372cfdd-f647-5803-be14-c4241cc2b853
-- title:
--   EZ: d D succ eq obj D
-- statement:
--   The EZ construction uses the d D succ eq obj D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyCompShuffleHomotopicId.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyCompShuffleHomotopicId.lean#L20-L24

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeContractingHomotopy
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwOCommDStatement
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyCompShuffleHomotopicId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
open GlobalTheory GlobalTheory.EZ

theorem GlobalTheory.EZ.dD_succ_eq_objD (n : ℕ) : dD (n + 1) n = AlternatingFaceMapComplex.objD diagOp n := by sorry
