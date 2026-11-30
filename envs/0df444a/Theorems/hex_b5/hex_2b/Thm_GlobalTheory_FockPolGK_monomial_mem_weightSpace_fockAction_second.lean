-- Prove2me | Theorems.hex_b5.hex_2b.Thm_GlobalTheory_FockPolGK_monomial_mem_weightSpace_fockAction_second
-- name    : GlobalTheory.FockPolGK.monomial_mem_weightSpace_fockAction_second
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:29:00.890128+00:00
-- url     : https://prove2.me/theorems/b52b5d29-1566-5f93-adf1-8207fcfe9ff9
-- title:
--   Fock Pol GK: monomial mem weight Space fock Action second
-- statement:
--   The Fock Pol GK construction uses the monomial mem weight Space fock Action second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockPolynomialsLocallyFiniteRationalWeights.lean#L120-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockPolynomialsLocallyFiniteRationalWeights.lean#L120-L130

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockPolGK

theorem GlobalTheory.FockPolGK.monomial_mem_weightSpace_fockAction_second {p q r s : ℕ} (α : Ln p q r s →₀ ℕ) :
    (monomial α 1 : Pol p q r s) ∈ wtSub (fockAct2 p q r s)
      (fun c => ∑ a, signQ a c * ((α (a, c) : ℚ) + 1 / 2)) := by sorry
