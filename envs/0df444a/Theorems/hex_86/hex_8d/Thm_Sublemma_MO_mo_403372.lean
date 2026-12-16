-- Prove2me | Theorems.hex_86.hex_8d.Thm_Sublemma_MO_mo_403372
-- name    : Sublemma.MO.mo_403372
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:17.460528+00:00
-- url     : https://prove2.me/theorems/868d69b4-78bd-597c-84bc-6f420713f5a4
-- title:
--   Avoiding two residues modulo each of two coprime moduli
-- statement:
--   Let $p,q$ be coprime positive integers. Exclude two distinct residue classes modulo $p$ and two distinct classes modulo $q$. Show that exactly $(p-2)(q-2)$ classes modulo $pq$ survive.
-- source:
--   https://mathoverflow.net/questions/403372

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Tauto
import Definitions.hex_fb.hex_f8.Def_Sublemma_Defs_mo_403372

set_option autoImplicit false

open Sublemma.Defs.mo_403372
open Problem

namespace Sublemma.MO
theorem mo_403372 : ∀ (p q : ℕ) [NeZero p] [NeZero q] (hpq : p.Coprime q)
    (a b : ZMod p) (c d : ZMod q), a ≠ b → c ≠ d →
    (survivors p q hpq a b c d).card = (p-2)*(q-2) := by sorry
end Sublemma.MO
