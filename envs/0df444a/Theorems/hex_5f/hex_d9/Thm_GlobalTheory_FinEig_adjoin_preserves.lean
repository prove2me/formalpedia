-- Prove2me | Theorems.hex_5f.hex_d9.Thm_GlobalTheory_FinEig_adjoin_preserves
-- name    : GlobalTheory.FinEig.adjoin_preserves
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:08:55.633083+00:00
-- url     : https://prove2.me/theorems/5fd9a468-fe6a-5a51-9c62-41b64ecdc837
-- title:
--   Fin Eig: adjoin preserves
-- statement:
--   The Fin Eig construction uses the adjoin preserves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfCommutingFiniteAlgebraJointEi.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfCommutingFiniteAlgebraJointEi.lean#L25-L31

import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_46.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfCommutingFiniteAlgebraJointEi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.FinEig
open Polynomial
variable {M : Type} [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.FinEig.adjoin_preserves (N : Submodule ℂ M) (s : Set (Module.End ℂ M)) (hs : ∀ u ∈ s, ∀ v ∈ N, u v ∈ N)
    {b : Module.End ℂ M} (hb : b ∈ Algebra.adjoin ℂ s) : ∀ v ∈ N, b v ∈ N := by sorry
