-- Prove2me | Theorems.hex_a6.hex_73.Thm_GlobalTheory_Harm_exists_colAct_eq_aeval
-- name    : GlobalTheory.Harm.exists_colAct_eq_aeval
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:01:06.841954+00:00
-- url     : https://prove2.me/theorems/a6733192-4cf2-52c6-9700-a2d50331658d
-- title:
--   Harm: exists col Act eq aeval
-- statement:
--   The Harm construction uses the exists col Act eq aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L223-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L223-L260

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}
variable [Fintype κ] [DecidableEq κ] [DecidableEq T]

theorem GlobalTheory.Harm.exists_colAct_eq_aeval (t : T) {k l : κ} (hkl : k ≠ l) (s : R) :
    ∃ g : T → GL κ R, ∀ P : Poly R T p q κ,
      colAct R T p q κ g P = aeval (fun v => X v + s • colDer R p q t k l (X v)) P := by sorry
