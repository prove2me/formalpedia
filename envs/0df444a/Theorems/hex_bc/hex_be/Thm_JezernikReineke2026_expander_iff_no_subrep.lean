-- Prove2me | Theorems.hex_bc.hex_be.Thm_JezernikReineke2026_expander_iff_no_subrep
-- name    : JezernikReineke2026.expander_iff_no_subrep
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:57:59.810417+00:00
-- url     : https://prove2.me/theorems/bcbef936-5914-5752-865b-eff9e7b45339
-- title:
--   Section 2: expanders are exactly the tuples without small subrepresentations
-- statement:
--   T is an eps-expander if and only if for every subrepresentation (U, W) with 2 dim U <= n we have (1 + eps) dim U <= dim W.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 2

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem expander_iff_no_subrep {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) (ε : ℝ) :
    IsExpander F T ε ↔ ∀ U W : Submodule F (Fin n → F), IsSubrep F T U W → 2 * finrank F U ≤ n →
      (1 + ε) * (finrank F U : ℝ) ≤ (finrank F W : ℝ) := by
  sorry

end JezernikReineke2026
