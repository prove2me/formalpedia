-- Prove2me | Theorems.hex_b0.hex_66.Thm_GlobalTheory_AntiInvFrac_fracId_of_antiInv
-- name    : GlobalTheory.AntiInvFrac.fracId_of_antiInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:38:48.400488+00:00
-- url     : https://prove2.me/theorems/b0667f5d-c295-5a09-9c9e-a615b18c9b25
-- title:
--   Anti Inv Frac: frac Id of anti Inv
-- statement:
--   The Anti Inv Frac construction uses the frac Id of anti Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmSkewIdealFractionalIdeal.lean#L9-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmSkewIdealFractionalIdeal.lean#L9-L51

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_37.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmSkewIdealFractionalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
open GlobalTheory GlobalTheory.AntiInvFrac

theorem GlobalTheory.AntiInvFrac.fracId_of_antiInv : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (M : Submodule (OF E) E) (ξ : E), ξ ≠ 0 → bar ξ = -ξ →
    (∀ m ∈ M, bar m = -m) → IsUnit M → ∃ 𝔠 : FracId (FR E), ∀ a : FR E, a ∈ 𝔠.elt ↔ (a : E) * ξ ∈ M := by sorry
