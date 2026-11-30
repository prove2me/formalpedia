-- Prove2me | Theorems.hex_9c.hex_1a.Thm_P2M_GlobalTheory_ClassFin_OrbitProper_act_mul__0677728aa60b
-- name    : P2M_GlobalTheory_ClassFin_OrbitProper_act_mul__0677728aa60b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:15:59.818214+00:00
-- url     : https://prove2.me/theorems/9c1aa292-b53b-479a-9408-b8f6ec8185ce
-- title:
--   P2 M Global Theory Class Fin Orbit Proper act mul  0677728aa60b: P2 M Global Theory Class Fin Orbit Proper act mul  0677728aa60b
-- statement:
--   The P2 M Global Theory Class Fin Orbit Proper act mul  0677728aa60b construction uses the P2 M Global Theory Class Fin Orbit Proper act mul  0677728aa60b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L27-L30

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorSLOrbitMapProperOfIsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.OrbitProper
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {m : ℕ} (d : Fin m → ℕ)
omit [DecidableEq ι]

theorem P2M_GlobalTheory_ClassFin_OrbitProper_act_mul__0677728aa60b (t : TIdx ι d → ℂ) (y z : Matrix ι ι ℂ) :
    act d t (y * z) = act d (act d t y) z := by sorry

alias «GlobalTheory».«ClassFin».«OrbitProper».«act_mul'» := P2M_GlobalTheory_ClassFin_OrbitProper_act_mul__0677728aa60b
