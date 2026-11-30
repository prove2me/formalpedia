-- Prove2me | Theorems.hex_73.hex_ec.Thm_GlobalTheory_FinTF_lift_ev
-- name    : GlobalTheory.FinTF.lift_ev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:16:02.443831+00:00
-- url     : https://prove2.me/theorems/73ec66ac-c6a2-5471-9597-057f36eadf10
-- title:
--   Fin TF: lift ev
-- statement:
--   The Fin TF construction uses the lift ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L163-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L163-L182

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

theorem GlobalTheory.FinTF.lift_ev {Γ K : Subgroup G} (ξ : Representation ℂ Γ W)
    (hloc : ∀ x : G, Finite (GlobalTheory.LKLoc.locPart Γ K x)) (φ : G → W)
    (h1 : ∀ γ : Γ, ∀ g, φ ((γ : G) * g) = ξ γ (φ g)) (h2 : ∀ k ∈ K, ∀ g, φ (g * k) = φ g) (g : G) :
    lift Γ K ξ (fun q => φ (Quotient.out q)) g = φ g := by sorry
