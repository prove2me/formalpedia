-- Prove2me | Theorems.hex_58.hex_7d.Thm_P2M_GlobalTheory_ClassFin_OrbitProper_tpow_mul__8dca4ceb42f7
-- name    : P2M_GlobalTheory_ClassFin_OrbitProper_tpow_mul__8dca4ceb42f7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:24:51.326499+00:00
-- url     : https://prove2.me/theorems/587d0f0f-0998-41b2-be8f-0687c044f601
-- title:
--   P2 M Global Theory Class Fin Orbit Proper tpow mul  8dca4ceb42f7: P2 M Global Theory Class Fin Orbit Proper tpow mul  8dca4ceb42f7
-- statement:
--   The P2 M Global Theory Class Fin Orbit Proper tpow mul  8dca4ceb42f7 construction uses the P2 M Global Theory Class Fin Orbit Proper tpow mul  8dca4ceb42f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L11-L16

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
omit [DecidableEq ι]

theorem P2M_GlobalTheory_ClassFin_OrbitProper_tpow_mul__8dca4ceb42f7 (n : ℕ) (y z : Matrix ι ι ℂ) : tpow n (y * z) = tpow n y * tpow n z := by sorry

alias «GlobalTheory».«ClassFin».«OrbitProper».«tpow_mul'» := P2M_GlobalTheory_ClassFin_OrbitProper_tpow_mul__8dca4ceb42f7
