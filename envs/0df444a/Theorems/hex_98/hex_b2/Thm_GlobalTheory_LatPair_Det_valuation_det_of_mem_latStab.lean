-- Prove2me | Theorems.hex_98.hex_b2.Thm_GlobalTheory_LatPair_Det_valuation_det_of_mem_latStab
-- name    : GlobalTheory.LatPair.Det.valuation_det_of_mem_latStab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:03:52.575077+00:00
-- url     : https://prove2.me/theorems/98b2ece2-b8f5-5529-b617-3d30a1ec6e95
-- title:
--   Det: valuation det of mem lat Stab
-- statement:
--   The Det construction uses the valuation det of mem lat Stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedCharacterDetLatticeStabilizerEqOne.lean#L103-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedCharacterDetLatticeStabilizerEqOne.lean#L103-L112

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_1f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedCharacterDetLatticeStabilizerEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinPl GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.LatPair GlobalTheory.LatPair.Det
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.LatPair.Det.valuation_det_of_mem_latStab {L : Submodule 𝒪[k] (n → k)} [L.IsLattice k] {g : GL n k} (hg : g ∈ latStab L) :
    valuation k ((Matrix.GeneralLinearGroup.det g : kˣ) : k) = 1 := by sorry
