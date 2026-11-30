-- Prove2me | Theorems.hex_b5.hex_a6.Thm_GlobalTheory_Harm_mem_ker_mulVecLin_of
-- name    : GlobalTheory.Harm.mem_ker_mulVecLin_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:01:43.608998+00:00
-- url     : https://prove2.me/theorems/b5a6298a-6f38-454d-8a8c-3ad48e103ec4
-- title:
--   Harm: mem ker mul Vec Lin of
-- statement:
--   The Harm construction uses the mem ker mul Vec Lin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L107-L109

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {κ ι ι' : Type*} [Fintype κ]

theorem GlobalTheory.Harm.mem_ker_mulVecLin_of (ε : ι → κ → K) (x : κ → K) :
    x ∈ LinearMap.ker (Matrix.of ε).mulVecLin ↔ ∀ a, ε a ⬝ᵥ x = 0 := by sorry
