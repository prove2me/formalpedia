-- Prove2me | Theorems.hex_c2.hex_48.Thm_GlobalTheory_LagrFrame_span_le_ker
-- name    : GlobalTheory.LagrFrame.span_le_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:42:29.154121+00:00
-- url     : https://prove2.me/theorems/c248609c-b776-4ff8-a9dc-7bc7573ef0e5
-- title:
--   Lagr Frame: span le ker
-- statement:
--   The Lagr Frame construction uses the span le ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCombinedIsotropic.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianCombinedIsotropic.lean#L76-L82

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

theorem GlobalTheory.LagrFrame.span_le_ker {m : ℕ} (g : Fin m → (κ → k) × (κ → k)) (hi : Iso g) :
    Submodule.span k (Set.range g) ≤ LinearMap.ker (pairMap g) := by sorry
