-- Prove2me | Theorems.hex_98.hex_02.Thm_BN_dotProduct_mulVec_adjMatrix_eq_zero_of_supported_on_nonedge
-- name    : BN.dotProduct_mulVec_adjMatrix_eq_zero_of_supported_on_nonedge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:38.99394+00:00
-- url     : https://prove2.me/theorems/9802ab08-a8ff-4501-8da9-5eb6ea88f6fb
-- title:
--   BN: dot Product mul Vec adj Matrix eq zero of supported on nonedge
-- statement:
--   The adjacency quadratic form vanishes on vectors supported on a nonedge.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L49-L60
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L49-L60

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem BN.dotProduct_mulVec_adjMatrix_eq_zero_of_supported_on_nonedge
    {i j : V} (hij : i ≠ j) (hna : ¬ G.Adj i j) {x : V → ℝ}
    (hx : ∀ v, v ∉ ({i, j} : Finset V) → x v = 0) :
    x ⬝ᵥ G.adjMatrix ℝ *ᵥ x = 0 := by sorry
