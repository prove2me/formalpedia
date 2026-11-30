-- Prove2me | Theorems.hex_b9.hex_cf.Thm_GlobalTheory_LagrFrame_form_apply
-- name    : GlobalTheory.LagrFrame.form_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:00:18.562748+00:00
-- url     : https://prove2.me/theorems/b9cf2913-1259-414e-b361-068621dc0b12
-- title:
--   Lagr Frame: form apply
-- statement:
--   The Lagr Frame construction uses the form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCombinedIsotropic.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCombinedIsotropic.lean#L21-L22

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory
open GlobalTheory.LagrFrame
variable {k : Type} [Field k] {κ : Type} [Fintype κ]

theorem GlobalTheory.LagrFrame.form_apply (w w' : (κ → k) × (κ → k)) :
    form w w' = w.1 ⬝ᵥ w'.2 - w'.1 ⬝ᵥ w.2 := by sorry
