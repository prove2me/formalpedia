-- Prove2me | Theorems.hex_9e.hex_a2.Thm_CookPvsNP_checkLang_short_modify
-- name    : CookPvsNP.checkLang_short_modify
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T07:32:36.027116+00:00
-- url     : https://prove2.me/theorems/9ea27ae7-8cc2-5f55-b167-af0e209bf7ec
-- title:
--   Changing a checking relation on short inputs keeps it in P
-- statement:
--   Let $L_R\in\mathrm{P}$ and $m\in\mathbb N$. If $R'(w,y)\iff R(w,y)$ whenever $|w|\ge m$, and $R'(w,y)$ implies $|y|\le m$ whenever $|w|<m$, then $L_{R'}\in\mathrm{P}$. Proof idea: the pairs with $|w|<m$ and $R'(w,y)$ form a finite set (the alphabets are finite), so a machine can first measure $|w|$ up to $m$, use a finite table for short $w$, and otherwise run the checker for $R$. This states a known textbook fact; it is a child of a proof sketch for CookPvsNP.mem_NP_of_polyReducible.
-- source:
--   S. Cook, The P versus NP problem (Clay Mathematics Institute official problem description), Section 1 and Definition 3; standard closure facts used for Cook's Proposition 1(b)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

namespace CookPvsNP

theorem checkLang_short_modify {Sym Sym₁ : Type} [Fintype Sym] [Fintype Sym₁]
    (R R' : List Sym → List Sym₁ → Prop) (m : ℕ) (hR : checkLang R ∈ P (Option (Sym ⊕ Sym₁)))
    (hlong : ∀ w y, m ≤ w.length → (R' w y ↔ R w y))
    (hshort : ∀ w y, w.length < m → R' w y → y.length ≤ m) :
    checkLang R' ∈ P (Option (Sym ⊕ Sym₁)) := by sorry

end CookPvsNP
