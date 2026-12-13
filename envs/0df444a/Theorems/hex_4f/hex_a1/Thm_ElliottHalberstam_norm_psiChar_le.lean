-- Prove2me | Theorems.hex_4f.hex_a1.Thm_ElliottHalberstam_norm_psiChar_le
-- name    : ElliottHalberstam.norm_psiChar_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:48:47.289322+00:00
-- url     : https://prove2.me/theorems/4fa137a6-c686-55f0-934c-6a05a8d6ab99
-- title:
--   |ψ(x, χ)| ≤ φ(q)E_ψ(x; q) for non-principal χ
-- statement:
--   For a non-principal Dirichlet character $\chi$ modulo $q$ and real $x$,
--   $$|\psi(x,\chi)| \le \varphi(q)\,E_\psi(x;q),$$
--   where $\psi(x,\chi) = \sum_{n\le x}\Lambda(n)\chi(n)$ and $E_\psi(x;q) = \max_{(a,q)=1}|\psi(x;q,a) - \psi(x)/\varphi(q)|$.
--
--   _Role:_ bounds character sums for small moduli by the Siegel–Walfisz error term.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SmallModuli.lean#L53-L65

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_psiChar_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (x : ℝ) :
    ‖psiChar x χ‖ ≤ q.totient * EPsi x q := by sorry
