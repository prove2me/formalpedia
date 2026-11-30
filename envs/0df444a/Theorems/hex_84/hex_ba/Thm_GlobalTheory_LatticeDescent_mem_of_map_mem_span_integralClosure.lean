-- Prove2me | Theorems.hex_84.hex_ba.Thm_GlobalTheory_LatticeDescent_mem_of_map_mem_span_integralClosure
-- name    : GlobalTheory.LatticeDescent.mem_of_map_mem_span_integralClosure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:41:38.715022+00:00
-- url     : https://prove2.me/theorems/84ba3a2b-bdb9-4874-91a0-f44091499daa
-- title:
--   Lattice Descent: mem of map mem span integral Closure
-- statement:
--   The Lattice Descent construction uses the mem of map mem span integral Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfMapMemSpanIntegralClosure.lean#L38-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfMapMemSpanIntegralClosure.lean#L38-L113

import Mathlib
import Definitions.hex_6c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfMapMemSpanIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped nonZeroDivisors
open GlobalTheory
open GlobalTheory.LatticeDescent

theorem GlobalTheory.LatticeDescent.mem_of_map_mem_span_integralClosure :
    ∀ (A K L : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
      [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] (n : ℕ)
      (P : Submodule A (Fin n → K)), Module.Finite A P → Module.Projective A P →
      Submodule.span K (P : Set (Fin n → K)) = ⊤ → ∀ v : Fin n → K,
      (fun i => algebraMap K L (v i)) ∈ Submodule.span (integralClosure A L)
        ((fun (w : Fin n → K) (i : Fin n) => algebraMap K L (w i)) '' (P : Set (Fin n → K))) →
      v ∈ P := by sorry
