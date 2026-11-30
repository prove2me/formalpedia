-- Prove2me | Theorems.hex_58.hex_83.Thm_GlobalTheory_LKLoc_GLOneUnit_sig_eq_of_mem
-- name    : GlobalTheory.LKLoc.GLOneUnit.sig_eq_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:25:08.243318+00:00
-- url     : https://prove2.me/theorems/5883c32e-64b0-5aff-8f10-5ac4a8c4a71f
-- title:
--   GLOne Unit: sig eq of mem
-- statement:
--   The GLOne Unit construction uses the sig eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NvEqOneOfIsCompact.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NvEqOneOfIsCompact.lean#L62-L69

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

theorem GlobalTheory.LKLoc.GLOneUnit.sig_eq_of_mem (g : GL (Fin 1) (Kn p K r))
    (hg : (((g : Matrix (Fin 1) (Fin 1) (Kn p K r)) 0 0 : Kn p K r) : PadicAlgCl p) ∈ K) :
    sig p K 1 r g = g := by sorry
