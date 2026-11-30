-- Prove2me | Theorems.hex_ca.hex_83.Thm_GlobalTheory_LagrFrame_pairMap_apply
-- name    : GlobalTheory.LagrFrame.pairMap_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:59:57.352136+00:00
-- url     : https://prove2.me/theorems/ca8321f1-e25c-4f8d-95f0-9bfc67283cd2
-- title:
--   Lagr Frame: pair Map apply
-- statement:
--   The Lagr Frame construction uses the pair Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCombinedIsotropic.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCombinedIsotropic.lean#L44-L45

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

theorem GlobalTheory.LagrFrame.pairMap_apply {m : ℕ} (g : Fin m → (κ → k) × (κ → k)) (v) (j : Fin m) :
    pairMap g v j = form v (g j) := by sorry
