-- Prove2me | Theorems.hex_52.hex_56.Thm_GlobalTheory_GLintLattice_mem_span_basisFun_iff
-- name    : GlobalTheory.GLintLattice.mem_span_basisFun_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:53:20.986656+00:00
-- url     : https://prove2.me/theorems/525605c4-2f08-4b23-8553-cc7547c62f93
-- title:
--   GLint Lattice: mem span basis Fun iff
-- statement:
--   The GLint Lattice construction uses the mem span basis Fun iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StdLatticeMapEqIffMemGLintValuationSubring.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StdLatticeMapEqIffMemGLintValuationSubring.lean#L10-L19

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_ac.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdLatticeMapEqIffMemGLintValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.GLintLattice
variable {K : Type} [Field K] (A : ValuationSubring K) {r : ℕ}

theorem GlobalTheory.GLintLattice.mem_span_basisFun_iff (y : Fin r → K) :
    y ∈ Submodule.span A (Set.range (Pi.basisFun K (Fin r))) ↔ ∀ i, y i ∈ A := by sorry
