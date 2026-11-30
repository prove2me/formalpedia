-- Prove2me | Theorems.hex_b9.hex_2a.Thm_GlobalTheory_LKLoc_GLOneUnit_nv_pos
-- name    : GlobalTheory.LKLoc.GLOneUnit.nv_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:25:34.475123+00:00
-- url     : https://prove2.me/theorems/b92a82b2-80b1-5756-8d18-33a0f86c2747
-- title:
--   GLOne Unit: nv pos
-- statement:
--   The GLOne Unit construction uses the nv pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NvEqOneOfIsCompact.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NvEqOneOfIsCompact.lean#L22-L25

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_a4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NvEqOneOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
noncomputable section
open GlobalTheory GlobalTheory.LKLoc GlobalTheory.LKLoc.GLOneUnit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)

theorem GlobalTheory.LKLoc.GLOneUnit.nv_pos (g : GL (Fin 1) (Kn p K r)) : 0 < nv p K r g := by sorry
