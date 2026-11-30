-- Prove2me | Theorems.hex_62.hex_42.Thm_GlobalTheory_SylvesterInertia_re_quad_eq_sum
-- name    : GlobalTheory.SylvesterInertia.re_quad_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:39:44.255399+00:00
-- url     : https://prove2.me/theorems/6242a053-3e69-590b-a488-9717b229bd8e
-- title:
--   Sylvester Inertia: re quad eq sum
-- statement:
--   The Sylvester Inertia construction uses the re quad eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeCardOfVanish.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeCardOfVanish.lean#L7-L28

import Mathlib
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIntMulIntegral
import Definitions.hex_5a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeCardOfVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open GlobalTheory GlobalTheory.SylvesterInertia

theorem GlobalTheory.SylvesterInertia.re_quad_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) (u : Fin n → ℂ) :
    (star u ⬝ᵥ M *ᵥ u).re = ∑ i, hM.eigenvalues i * Complex.normSq
      ((star (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *ᵥ u) i) := by sorry
