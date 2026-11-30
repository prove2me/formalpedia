-- Prove2me | Theorems.hex_5f.hex_b0.Thm_GlobalTheory_Doubling_mem_orth
-- name    : GlobalTheory.Doubling.mem_orth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:47:19.406775+00:00
-- url     : https://prove2.me/theorems/5fb027f0-25d7-5bc3-aa2b-adf9e829d97f
-- title:
--   Doubling: mem orth
-- statement:
--   The Doubling construction uses the mem orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaximalIsotropicDoubled.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaximalIsotropicDoubled.lean#L54-L61

import Mathlib
import Definitions.hex_b0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaximalIsotropicDoubled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Doubling
variable {E : Type} [Field E] {r : ℕ}

theorem GlobalTheory.Doubling.mem_orth (c : E ≃+* E) (J : Matrix (Fin r) (Fin r) E) (S : Submodule E (Fin r → E))
    (v : Fin r → E) :
    v ∈ (⨅ x ∈ S, LinearMap.ker (Matrix.toLin' (Matrix.of fun (_ : Unit) j => ∑ i, c (x i) * J i j)))
      ↔ ∀ x ∈ S, (fun i => c (x i)) ⬝ᵥ J.mulVec v = 0 := by sorry
