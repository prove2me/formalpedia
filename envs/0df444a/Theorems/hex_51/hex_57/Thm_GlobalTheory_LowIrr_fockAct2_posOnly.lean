-- Prove2me | Theorems.hex_51.hex_57.Thm_GlobalTheory_LowIrr_fockAct2_posOnly
-- name    : GlobalTheory.LowIrr.fockAct2_posOnly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:47:49.487157+00:00
-- url     : https://prove2.me/theorems/51578ab3-e78d-575f-a2b2-de18ada3d773
-- title:
--   Low Irr: fock Act2 pos Only
-- statement:
--   The Low Irr construction uses the fock Act2 pos Only property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionRowCapelliFormula.lean#L13-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionRowCapelliFormula.lean#L13-L43

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_15.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionRowCapelliFormula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowIrr

theorem GlobalTheory.LowIrr.fockAct2_posOnly (P Q R S : ℕ) (f : Pol P Q R S) (hf : ∀ l ∈ f.vars, linePos l = true) :
    (∀ c d : Fin R, fockAct2 P Q R S (Eab (.inl c) (.inl d)) f =
      GlobalTheory.Capelli.rowOp ℂ (zR P Q R S) c d f + (if c = d then (((P : ℂ) - Q) / 2) else 0) • f) ∧
    (∀ c d : Fin S, fockAct2 P Q R S (Eab (.inr c) (.inr d)) f =
      GlobalTheory.Capelli.rowOp ℂ (yS P Q R S) c d f + (if c = d then (((Q : ℂ) - P) / 2) else 0) • f) := by sorry
