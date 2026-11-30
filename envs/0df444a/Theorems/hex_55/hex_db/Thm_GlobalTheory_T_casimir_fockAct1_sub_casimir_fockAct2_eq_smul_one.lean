-- Prove2me | Theorems.hex_55.hex_db.Thm_GlobalTheory_T_casimir_fockAct1_sub_casimir_fockAct2_eq_smul_one
-- name    : GlobalTheory.T.casimir_fockAct1_sub_casimir_fockAct2_eq_smul_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:18:38.201131+00:00
-- url     : https://prove2.me/theorems/55db7769-b644-54cd-bf8c-69520419316f
-- title:
--   T: casimir fock Act1 sub casimir fock Act2 eq smul one
-- statement:
--   The T construction uses the casimir fock Act1 sub casimir fock Act2 eq smul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirFockAct1SubCasimirFockAct2Statement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirFockAct1SubCasimirFockAct2Statement.lean#L7-L8

import Mathlib
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ad.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.casimir_fockAct1_sub_casimir_fockAct2_eq_smul_one : ∀ (p q r s : ℕ), casimir (fockAct1 p q r s) - casimir (fockAct2 p q r s) = ((((p + q : ℕ) : ℂ) * ((r + s : ℕ) : ℂ) * (((r + s : ℕ) : ℂ) - ((p + q : ℕ) : ℂ))) / 4) • (1 : Module.End ℂ (Pol p q r s)) := by sorry
