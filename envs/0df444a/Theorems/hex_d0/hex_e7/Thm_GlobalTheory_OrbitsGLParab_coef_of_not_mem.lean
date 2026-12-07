-- Prove2me | Theorems.hex_d0.hex_e7.Thm_GlobalTheory_OrbitsGLParab_coef_of_not_mem
-- name    : GlobalTheory.OrbitsGLParab.coef_of_not_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:59:34.522918+00:00
-- url     : https://prove2.me/theorems/d0e726e8-1a84-5771-b3e8-d385781f9546
-- title:
--   Orbits GLParab: coef of not mem
-- statement:
--   The Orbits GLParab construction uses the coef of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlParabolicOrbitRepresentatives.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlParabolicOrbitRepresentatives.lean#L31-L34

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

theorem GlobalTheory.OrbitsGLParab.coef_of_not_mem (X : Matrix (Fin n) (Fin m) k) {j : Fin m}
    (hj : cols X j ∉ Submodule.span k (cols X '' Set.Ioi j)) (i : Fin m) : coef X i j = 0 := by sorry
