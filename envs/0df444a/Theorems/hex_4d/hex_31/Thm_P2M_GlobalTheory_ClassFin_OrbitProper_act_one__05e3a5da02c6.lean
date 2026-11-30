-- Prove2me | Theorems.hex_4d.hex_31.Thm_P2M_GlobalTheory_ClassFin_OrbitProper_act_one__05e3a5da02c6
-- name    : P2M_GlobalTheory_ClassFin_OrbitProper_act_one__05e3a5da02c6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:15:33.345405+00:00
-- url     : https://prove2.me/theorems/4d314215-8352-42cf-be44-208c4c8a73be
-- title:
--   P2 M Global Theory Class Fin Orbit Proper act one  05e3a5da02c6: P2 M Global Theory Class Fin Orbit Proper act one  05e3a5da02c6
-- statement:
--   The P2 M Global Theory Class Fin Orbit Proper act one  05e3a5da02c6 construction uses the P2 M Global Theory Class Fin Orbit Proper act one  05e3a5da02c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L32-L34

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

theorem P2M_GlobalTheory_ClassFin_OrbitProper_act_one__05e3a5da02c6 (t : TIdx ι d → ℂ) : act d t 1 = t := by sorry

alias «GlobalTheory».«ClassFin».«OrbitProper».«act_one'» := P2M_GlobalTheory_ClassFin_OrbitProper_act_one__05e3a5da02c6
