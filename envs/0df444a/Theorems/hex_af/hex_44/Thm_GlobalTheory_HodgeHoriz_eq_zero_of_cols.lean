-- Prove2me | Theorems.hex_af.hex_44.Thm_GlobalTheory_HodgeHoriz_eq_zero_of_cols
-- name    : GlobalTheory.HodgeHoriz.eq_zero_of_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:01:56.568693+00:00
-- url     : https://prove2.me/theorems/af44c2ff-f889-5cb6-a58a-a0d24987736a
-- title:
--   Hodge Horiz: eq zero of cols
-- statement:
--   The Hodge Horiz construction uses the eq zero of cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameFlagCurvature.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameFlagCurvature.lean#L37-L48

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_c0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeHoriz

theorem GlobalTheory.HodgeHoriz.eq_zero_of_cols {n m : ℕ} {H e : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ k l, form H (fun a => e a k) (fun a => e a l) = if k = l then 1 else 0)
    {B : Matrix (Fin m) (Fin n) ℂ} (hB : ∀ i, (B *ᵥ fun a => e a i) = 0) : B = 0 := by sorry
