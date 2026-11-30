-- Prove2me | Theorems.hex_d9.hex_38.Thm_GlobalTheory_LKLoc_GLOneUnit_exists_decomp
-- name    : GlobalTheory.LKLoc.GLOneUnit.exists_decomp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:57.857487+00:00
-- url     : https://prove2.me/theorems/d93823a7-387b-5252-8125-7328a845cc29
-- title:
--   GLOne Unit: exists decomp
-- statement:
--   The GLOne Unit construction uses the exists decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NvEqOneOfIsCompact.lean#L77-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NvEqOneOfIsCompact.lean#L77-L93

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

theorem GlobalTheory.LKLoc.GLOneUnit.exists_decomp (hK : FiniteDimensional ℚ_[p] K) (hr : 0 < r) (δ x : GL (Fin 1) (Kn p K r)) :
    ∃ t ∈ GlobalTheory.BCT.twCent (sig p K 1 r) δ, ∃ k ∈ Kint p K 1 r, x = t * k := by sorry
