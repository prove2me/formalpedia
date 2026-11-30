-- Prove2me | Theorems.hex_58.hex_a4.Thm_GlobalTheory_FinTF_cosetSet_finite
-- name    : GlobalTheory.FinTF.cosetSet_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:35:53.996291+00:00
-- url     : https://prove2.me/theorems/58a4ca9d-7ac2-5c86-a3ab-9704c72de072
-- title:
--   Fin TF: coset Set finite
-- statement:
--   The Fin TF construction uses the coset Set finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L74-L79

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq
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

theorem GlobalTheory.FinTF.cosetSet_finite {Γ K : Subgroup G} (hloc : ∀ x : G, Finite (GlobalTheory.LKLoc.locPart Γ K x)) (x g : G) :
    (cosetSet Γ K x g).Finite := by sorry
