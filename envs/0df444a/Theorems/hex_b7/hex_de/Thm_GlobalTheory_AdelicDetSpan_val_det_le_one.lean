-- Prove2me | Theorems.hex_b7.hex_de.Thm_GlobalTheory_AdelicDetSpan_val_det_le_one
-- name    : GlobalTheory.AdelicDetSpan.val_det_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:22:53.221183+00:00
-- url     : https://prove2.me/theorems/b7de14f4-b473-52d2-a723-148a2a1a1ec9
-- title:
--   Adelic Det Span: val det le one
-- statement:
--   The Adelic Det Span construction uses the val det le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanDetSetIffAdelicLatticeValuation.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanDetSetIffAdelicLatticeValuation.lean#L26-L31

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_5a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanDetSetIffAdelicLatticeValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdelicDetSpan
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.AdelicDetSpan.val_det_le_one {K Γ : Type} [CommRing K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, v (M i j) ≤ 1) : v M.det ≤ 1 := by sorry
