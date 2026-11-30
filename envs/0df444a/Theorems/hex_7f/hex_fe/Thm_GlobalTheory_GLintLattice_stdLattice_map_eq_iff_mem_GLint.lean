-- Prove2me | Theorems.hex_7f.hex_fe.Thm_GlobalTheory_GLintLattice_stdLattice_map_eq_iff_mem_GLint
-- name    : GlobalTheory.GLintLattice.stdLattice_map_eq_iff_mem_GLint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:52:45.817473+00:00
-- url     : https://prove2.me/theorems/7ffe6e85-8c63-48df-b5f7-02a82e8fc7a6
-- title:
--   GLint Lattice: std Lattice map eq iff mem GLint
-- statement:
--   The GLint Lattice construction uses the std Lattice map eq iff mem GLint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StdLatticeMapEqIffMemGLintValuationSubring.lean#L66-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StdLatticeMapEqIffMemGLintValuationSubring.lean#L66-L106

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

theorem GlobalTheory.GLintLattice.stdLattice_map_eq_iff_mem_GLint : ∀ (K : Type) [Field K] (A : ValuationSubring K) (r : ℕ)
    (x : GL (Fin r) K),
    (Submodule.span A (Set.range (Pi.basisFun K (Fin r)))).map
        ((x : Matrix (Fin r) (Fin r) K).mulVecLin.restrictScalars A) =
      Submodule.span A (Set.range (Pi.basisFun K (Fin r))) ↔
    x ∈ Formalism.UG.GLint (Fin r) A.toSubring := by sorry
