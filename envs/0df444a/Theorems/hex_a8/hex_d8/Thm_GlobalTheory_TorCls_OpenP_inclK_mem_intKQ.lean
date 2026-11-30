-- Prove2me | Theorems.hex_a8.hex_d8.Thm_GlobalTheory_TorCls_OpenP_inclK_mem_intKQ
-- name    : GlobalTheory.TorCls.OpenP.inclK_mem_intKQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:25:20.192427+00:00
-- url     : https://prove2.me/theorems/a8d8cc79-821e-543c-b6bb-766fe44a1328
-- title:
--   Open P: incl K mem int KQ
-- statement:
--   The Open P construction uses the incl K mem int KQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionModuleStructure.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionModuleStructure.lean#L54-L56

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionModuleStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.OpenP
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.TorCls.OpenP.inclK_mem_intKQ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ) (x : K)
    (h : (x : PadicAlgCl p) ∈ ReciprocityTheory.DiscreteGroups.LocalClassField.Obar p) : inclK p K r x ∈ intKQ p K r := by sorry
