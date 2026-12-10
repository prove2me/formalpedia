-- Prove2me | Theorems.hex_b9.hex_f6.Thm_JezernikReineke2026_eps_roots
-- name    : JezernikReineke2026.eps_roots
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:57:14.177924+00:00
-- url     : https://prove2.me/theorems/b9f615c9-12d3-5956-917a-b4345f2647ac
-- title:
--   Section 2: eps_opt and epsHat are the roots of P, and P(1) = -1
-- statement:
--   P(eps_opt) = 0, P(epsHat) = 0 and P(1) = -1, where P(x) = x^2 - (k + 1) x + (k - 1).
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 2

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem eps_roots (k : ℕ) : Ppoly k (epsOpt k) = 0 ∧ Ppoly k (epsHat k) = 0 ∧ Ppoly k 1 = -1 := by
  sorry

end JezernikReineke2026
