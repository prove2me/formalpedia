-- Prove2me | Theorems.hex_5f.hex_19.Thm_GlobalTheory_FinTF_lift_single
-- name    : GlobalTheory.FinTF.lift_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:16:04.740874+00:00
-- url     : https://prove2.me/theorems/5f198a62-34b9-585c-bf6a-286e55aa2d16
-- title:
--   Fin TF: lift single
-- statement:
--   The Fin TF construction uses the lift single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L100-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L100-L109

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
variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.FinTF.lift_single {Γ K : Subgroup G} (ξ : Representation ℂ Γ W)
    (q : DoubleCoset.Quotient (Γ : Set G) (K : Set G)) (w : W) (g : G) :
    lift Γ K ξ (Pi.single q w) g =
      (Nat.card (GlobalTheory.LKLoc.locPart Γ K (Quotient.out q)) : ℂ)⁻¹ •
        ∑ᶠ γ ∈ cosetSet Γ K (Quotient.out q) g, ξ γ w := by sorry
