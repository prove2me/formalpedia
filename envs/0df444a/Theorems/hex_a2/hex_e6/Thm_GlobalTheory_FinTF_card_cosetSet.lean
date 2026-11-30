-- Prove2me | Theorems.hex_a2.hex_e6.Thm_GlobalTheory_FinTF_card_cosetSet
-- name    : GlobalTheory.FinTF.card_cosetSet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:14:46.191216+00:00
-- url     : https://prove2.me/theorems/a2e6c462-ae42-569d-84e4-80e19745417c
-- title:
--   Fin TF: card coset Set
-- statement:
--   The Fin TF construction uses the card coset Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L81-L85

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.FinTF
variable {G : Type} [Group G]

theorem GlobalTheory.FinTF.card_cosetSet (Γ K : Subgroup G) (x : G) (γ₀ : Γ) (k : G) (hk : k ∈ K) :
    Nat.card (cosetSet Γ K x ((γ₀ : G) * x * k)) = Nat.card (GlobalTheory.LKLoc.locPart Γ K x) := by sorry
