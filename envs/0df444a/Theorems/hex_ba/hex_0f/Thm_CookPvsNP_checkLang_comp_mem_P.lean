-- Prove2me | Theorems.hex_ba.hex_0f.Thm_CookPvsNP_checkLang_comp_mem_P
-- name    : CookPvsNP.checkLang_comp_mem_P
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T07:32:35.913182+00:00
-- url     : https://prove2.me/theorems/ba0fdffd-7d91-5835-95d7-7d295960dfa7
-- title:
--   Pulling back a checking language along a polynomial-time map
-- statement:
--   If $f:\Sigma_1^*\to\Sigma_2^*$ is polynomial-time computable and $L_R\in\mathrm{P}$ for a checking relation $R\subseteq\Sigma_2^*\times\Sigma_3^*$, then the checking language of $R'(w,y):=R(f(w),y)$ is in $\mathrm{P}$. Proof idea: on input $s$, check that $s$ has the shape $w\#y$ (reject otherwise), compute $f(w)\#y$ in polynomial time, and run the checker for $R$. This states a known textbook fact; it is a child of a proof sketch for CookPvsNP.mem_NP_of_polyReducible.
-- source:
--   S. Cook, The P versus NP problem (Clay Mathematics Institute official problem description), Section 1 and Definition 3; standard closure facts used for Cook's Proposition 1(b)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

namespace CookPvsNP

theorem checkLang_comp_mem_P {Sym₁ Sym₂ Sym₃ : Type} [Fintype Sym₁] [Fintype Sym₂] [Fintype Sym₃]
    (f : List Sym₁ → List Sym₂) (hf : PolyTimeComputable f)
    (R : List Sym₂ → List Sym₃ → Prop) (hR : checkLang R ∈ P (Option (Sym₂ ⊕ Sym₃))) :
    checkLang (fun w y => R (f w) y) ∈ P (Option (Sym₁ ⊕ Sym₃)) := by sorry

end CookPvsNP
