-- Prove2me | Theorems.hex_67.hex_c0.Thm_GlobalTheory_FockEmbExp_Jm_diag
-- name    : GlobalTheory.FockEmbExp.Jm_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:28:43.169228+00:00
-- url     : https://prove2.me/theorems/67c0beb8-657a-409a-a3cb-42049d18a849
-- title:
--   Fock Emb Exp: Jm diag
-- statement:
--   The Fock Emb Exp construction uses the Jm diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDerivedActionsTensorMembers.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDerivedActionsTensorMembers.lean#L74-L77

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockEmbExp
open Formalism.BasicNotions.TH Matrix
open scoped Kronecker
variable {p q r s : ℕ}

theorem GlobalTheory.FockEmbExp.Jm_diag (p q : ℕ) :
    Jm p q = Matrix.diagonal fun a => if a.isLeft then (1 : ℂ) else -1 := by sorry
