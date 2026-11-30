-- Prove2me | Theorems.hex_93.hex_39.Thm_GlobalTheory_padicInt_ringHom_ext_of_isHausdorff
-- name    : GlobalTheory.padicInt_ringHom_ext_of_isHausdorff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:00:44.006534+00:00
-- url     : https://prove2.me/theorems/9339d797-ad1b-4c7d-9d04-511bd2e2d763
-- title:
--   Global Theory: padic Int ring Hom ext of is Hausdorff
-- statement:
--   The Global Theory construction uses the padic Int ring Hom ext of is Hausdorff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicIntRingHomExtOfIsHausdorff.lean#L6-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicIntRingHomExtOfIsHausdorff.lean#L6-L19

import Mathlib
import Definitions.hex_e7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntRingHomExtOfIsHausdorff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open GlobalTheory

theorem GlobalTheory.padicInt_ringHom_ext_of_isHausdorff : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsHausdorff (Ideal.span {(p : O)}) O]
  (f g : ℤ_[p] →+* O), f = g := by sorry
