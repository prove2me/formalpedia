-- Prove2me | Theorems.hex_db.hex_59.Thm_ElliottHalberstam_psiChar_eq_sum_psiMod
-- name    : ElliottHalberstam.psiChar_eq_sum_psiMod
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:48:24.980863+00:00
-- url     : https://prove2.me/theorems/db59a23b-31c5-5b4b-bcf4-c792a8c7f029
-- title:
--   ψ(x, χ) = Σ_{a unit} χ(a)ψ(x; q, a)
-- statement:
--   For a Dirichlet character $\chi$ modulo $q$ and real $x$,
--   $$\psi(x,\chi) = \sum_{a \in (\mathbb{Z}/q)^\times}\chi(a)\,\psi(x;q,a),$$
--   where $\psi(x,\chi) = \sum_{n\le x}\Lambda(n)\chi(n)$ and $\psi(x;q,a) = \sum_{n\le x,\,n\equiv a}\Lambda(n)$.
--
--   _Role:_ expresses a character sum through the progressions.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SmallModuli.lean#L21-L34

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.psiChar_eq_sum_psiMod (χ : DirichletCharacter ℂ q) (x : ℝ) :
    psiChar x χ = ∑ a : (ZMod q)ˣ, χ a * (psiMod x q a : ℂ) := by sorry
