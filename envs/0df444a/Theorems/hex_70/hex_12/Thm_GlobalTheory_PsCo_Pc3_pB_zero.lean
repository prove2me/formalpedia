-- Prove2me | Theorems.hex_70.hex_12.Thm_GlobalTheory_PsCo_Pc3_pB_zero
-- name    : GlobalTheory.PsCo.Pc3.pB_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:47:48.537274+00:00
-- url     : https://prove2.me/theorems/7012effe-f405-559b-a6e2-32d59f9aa2ec
-- title:
--   Pc3: p B zero
-- statement:
--   The Pc3 construction uses the p B zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PBConjTranspose.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PBConjTranspose.lean#L41-L42

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_21.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PBConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM inG Jm)
open GlobalTheory.PsCo.Pc1
open scoped Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
variable {n : ℕ}

theorem GlobalTheory.PsCo.Pc3.pB_zero (ε : Fin n → Bool) : pB ε 0 = 0 := by sorry
