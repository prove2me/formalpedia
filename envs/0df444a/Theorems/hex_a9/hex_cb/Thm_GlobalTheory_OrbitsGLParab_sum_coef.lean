-- Prove2me | Theorems.hex_a9.hex_cb.Thm_GlobalTheory_OrbitsGLParab_sum_coef
-- name    : GlobalTheory.OrbitsGLParab.sum_coef
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:01:56.727332+00:00
-- url     : https://prove2.me/theorems/a9cb966d-cd8c-5bed-be13-6546f53e5804
-- title:
--   Orbits GLParab: sum coef
-- statement:
--   The Orbits GLParab construction uses the sum coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlParabolicOrbitRepresentatives.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlParabolicOrbitRepresentatives.lean#L36-L42

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_2c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlParabolicOrbitRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.OrbitsGLParab
variable {k : Type} [Field k]
variable {n m : ℕ}

theorem GlobalTheory.OrbitsGLParab.sum_coef (X : Matrix (Fin n) (Fin m) k) {j : Fin m}
    (hj : cols X j ∈ Submodule.span k (cols X '' Set.Ioi j)) (r : Fin n) :
    ∑ i, X r i * coef X i j = X r j := by sorry
