-- Prove2me | Theorems.hex_7f.hex_83.Thm_GlobalTheory_FinTF_lift_smul
-- name    : GlobalTheory.FinTF.lift_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:00.385786+00:00
-- url     : https://prove2.me/theorems/7f831a8f-eeef-5c08-a1b5-0bf5e6544dc2
-- title:
--   Fin TF: lift smul
-- statement:
--   The Fin TF construction uses the lift smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L92-L98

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
variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.FinTF.lift_smul {Γ K : Subgroup G} (ξ : Representation ℂ Γ W) (c : ℂ)
    (v : DoubleCoset.Quotient (Γ : Set G) (K : Set G) → W) :
    lift Γ K ξ (c • v) = c • lift Γ K ξ v := by sorry
