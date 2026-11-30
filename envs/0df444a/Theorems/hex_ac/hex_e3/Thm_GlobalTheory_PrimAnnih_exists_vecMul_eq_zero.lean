-- Prove2me | Theorems.hex_ac.hex_e3.Thm_GlobalTheory_PrimAnnih_exists_vecMul_eq_zero
-- name    : GlobalTheory.PrimAnnih.exists_vecMul_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:18:27.90663+00:00
-- url     : https://prove2.me/theorems/ace3b649-3ddf-4140-8535-e404d96117d9
-- title:
--   Prim Annih: exists vec Mul eq zero
-- statement:
--   The Prim Annih construction uses the exists vec Mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveAnnihilator.lean#L44-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveAnnihilator.lean#L44-L93

import Mathlib
import Definitions.hex_16.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveAnnihilator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open GlobalTheory GlobalTheory.PrimAnnih

theorem GlobalTheory.PrimAnnih.exists_vecMul_eq_zero {W Ω ι κ : Type} [CommRing W] [IsDomain W] [Field Ω] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (f : W →+* Ω) (hf : Function.Injective f)
    (A : Matrix ι κ W) (x : ι → Ω) (hx : x ≠ 0) (h : x ᵥ* A.map f = 0) :
    ∃ w : ι → W, w ≠ 0 ∧ w ᵥ* A = 0 := by sorry
