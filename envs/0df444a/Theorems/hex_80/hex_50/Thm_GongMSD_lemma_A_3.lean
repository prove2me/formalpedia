-- Prove2me | Theorems.hex_80.hex_50.Thm_GongMSD_lemma_A_3
-- name    : GongMSD.lemma_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:22:22.340403+00:00
-- url     : https://prove2.me/theorems/80503166-1bd7-5a0e-990b-f4e857a04175
-- title:
--   Lemma A.3 — $AD_sA^{\mathsf T}=0$ with $s$ nowhere zero forces $\mathrm{rank}A\le\lfloor m/2\rfloor$
-- statement:
--   Let $s\in F^m$ with $s_i\ne0$ for all $i$, and $A$ a matrix with $m$ columns such that any two rows $a_i,a_j$ (including $i=j$) satisfy $T(a_i,a_j,s)=\sum_la_{il}a_{jl}s_l=0$. Then $\mathrm{rank}(A)\le\lfloor m/2\rfloor$.
--
--   Differences from the source:
--   - generalization: $s\in\mathbb F_q^m$, entries in $\mathbb F_q$ → any field $F$; reason: the proof ($\mathrm{im}(AD)^{\mathsf T}\subseteq\ker A$, $D$ invertible) holds over every field; specializes to $\mathbb F_q$
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Lemma A.3, p. 63

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Lemma A.3** (arXiv:2608.09727v1, p. 63; stated over any field). If `s ∈ F^m` has no zero entry
and every two rows `a_i, a_j` of `A` (including `i = j`) satisfy `Σ_l a_{il} a_{jl} s_l = 0`, then
`rank A ≤ ⌊m/2⌋`. -/
theorem lemma_A_3 {F : Type*} [Field F] {r m : ℕ} (sv : Fin m → F) (hs : ∀ l, sv l ≠ 0)
    (A : Matrix (Fin r) (Fin m) F) (hA : ∀ i j, ∑ l, A i l * A j l * sv l = 0) :
    A.rank ≤ m / 2 := by sorry

end GongMSD
