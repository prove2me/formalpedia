-- Prove2me | Theorems.hex_5b.hex_62.Thm_GlobalTheory_FinTF_support_finite
-- name    : GlobalTheory.FinTF.support_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:51:05.091218+00:00
-- url     : https://prove2.me/theorems/5b6277bf-b509-4130-a948-db4da563e01c
-- title:
--   Fin TF: support finite
-- statement:
--   The Fin TF construction uses the support finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L197-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L197-L205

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

theorem GlobalTheory.FinTF.support_finite {Γ K : Subgroup G} (hloc : ∀ x : G, Finite (GlobalTheory.LKLoc.locPart Γ K x)) (f : G → ℂ)
    (hfr : ∀ g, ∀ k ∈ K, f (g * k) = f g) (hfs : (Function.support (fun q : G ⧸ K => f q.out)).Finite) (x : G) :
    (Function.support fun γ : Γ => f (x⁻¹ * γ * x)).Finite := by sorry
