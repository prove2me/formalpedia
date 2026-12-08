-- Prove2me | Theorems.hex_b9.hex_93.Thm_GlobalTheory_HCF_FormsSub_foldr_zero
-- name    : GlobalTheory.HCF.FormsSub.foldr_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:04:13.085141+00:00
-- url     : https://prove2.me/theorems/b9938c86-0a33-5cf5-b0c9-69545405bbfb
-- title:
--   Forms Sub: foldr zero
-- statement:
--   The Forms Sub construction uses the foldr zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFiniteFormsGLSingleCharSpanMem.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFiniteFormsGLSingleCharSpanMem.lean#L114-L118

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_e8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSingleCharSpanMem
import Theorems.hex_2d.hex_60.Thm_GlobalTheory_FockCompare_WeylCreate_foldr_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.FormsSub
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.HCF.FormsSub.foldr_zero (χ : Module.End ℂ (Sm E a) → ℂ) (zs : List (Module.End ℂ (Sm E a))) :
    zs.foldr (fun z f => z f - χ z • f) (0 : Sm E a) = 0 := by sorry
