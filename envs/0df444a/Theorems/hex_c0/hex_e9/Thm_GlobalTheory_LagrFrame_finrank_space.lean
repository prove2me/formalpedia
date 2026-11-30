-- Prove2me | Theorems.hex_c0.hex_e9.Thm_GlobalTheory_LagrFrame_finrank_space
-- name    : GlobalTheory.LagrFrame.finrank_space
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:42:50.613469+00:00
-- url     : https://prove2.me/theorems/c0e9caca-750f-4229-a707-c324b6c0d710
-- title:
--   Lagr Frame: finrank space
-- statement:
--   The Lagr Frame construction uses the finrank space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCombinedIsotropic.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCombinedIsotropic.lean#L64-L65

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

theorem GlobalTheory.LagrFrame.finrank_space : Module.finrank k ((κ → k) × (κ → k)) = Fintype.card κ + Fintype.card κ := by sorry
