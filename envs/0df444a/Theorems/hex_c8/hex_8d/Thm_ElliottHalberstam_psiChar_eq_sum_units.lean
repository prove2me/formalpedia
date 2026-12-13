-- Prove2me | Theorems.hex_c8.hex_8d.Thm_ElliottHalberstam_psiChar_eq_sum_units
-- name    : ElliottHalberstam.psiChar_eq_sum_units
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:48:36.117772+00:00
-- url     : https://prove2.me/theorems/c88d1ee2-7f43-5d4f-a916-b5af08c1355b
-- title:
--   For non-principal χ, ψ(x, χ) = Σ_a χ(a)(ψ(x; q, a) − ψ(x)/φ(q))
-- statement:
--   For a non-principal Dirichlet character $\chi$ modulo $q$ and real $x$,
--   $$\psi(x,\chi) = \sum_{a \in (\mathbb{Z}/q)^\times}\chi(a)\Big(\psi(x;q,a) - \frac{\psi(x)}{\varphi(q)}\Big).$$
--
--   _Role:_ relates character sums to the error terms in progressions.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SmallModuli.lean#L36-L51

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.psiChar_eq_sum_units {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (x : ℝ) :
    psiChar x χ = ∑ a : (ZMod q)ˣ,
      χ a * ((psiMod x q a - Chebyshev.psi x / (q.totient : ℝ) : ℝ) : ℂ) := by sorry
