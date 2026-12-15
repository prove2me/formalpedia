-- Prove2me | Theorems.hex_72.hex_ca.Thm_RamanujanLostNotebook_PartI_theorem_7_2_1_expansion
-- name    : RamanujanLostNotebook.PartI.theorem_7_2_1_expansion
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T05:09:08.157887+00:00
-- url     : https://prove2.me/theorems/72cadfbc-5bdf-4f23-8eef-e4e651bf9aa3
-- title:
--   Odd-character all-orders expansion
-- statement:
--   For each real primitive nonprincipal odd character χ modulo k≥3, all residue products converge and are positive on x>0. The normalized logarithmic remainder G has the Poincare expansion ∑_{n≥1}a_{2n}x^{2n}: every fixed prefix has remainder o(x^(2N)). Here a_ν=4Γ(ν)ζ(ν)L(ν+1,χ)/(2π/√k)^{2ν+1}, ζ(s)=∑_{n≥1}n^{-s}, and L(s,χ)=∑_{n≥1}χ(n)n^{-s} in increasing-index order; the implementation groups complete periods at s=1. Write P(x)=∏_{r=1}^{k−1}(e^{−rx};e^{−kx})∞^{−χ(r)}, M_j=∑_{r=1}^{k−1}χ(r)r^j, and G(x)=log P(x)−(M₁/k)log(kx)−∑_{r=1}^{k−1}χ(r)log Γ(r/k).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Theorem 7.2.1, p. 181, eq. (7.2.1)–(7.2.3).

import Mathlib
import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_83.hex_35.Def_RamanujanLostNotebook_PartI_ch07_ch07OddG
import Definitions.hex_d6.hex_4b.Def_RamanujanLostNotebook_PartI_ch07_ch07Poch
import Definitions.hex_00.hex_a9.Def_RamanujanLostNotebook_PartI_ch07_ch07PochConverges
import Definitions.hex_38.hex_3e.Def_RamanujanLostNotebook_PartI_ch07_ch07Primitive
import Definitions.hex_8d.hex_29.Def_RamanujanLostNotebook_PartI_ch07_ch07Product
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open Filter Asymptotics

namespace RamanujanLostNotebook.PartI
theorem theorem_7_2_1_expansion (k : ℕ) (χ : ℕ → ℝ) (hk : 3 ≤ k)
    (hχ : ch07Primitive k χ) (hodd : χ (k - 1) = -1) :
    (∀ x : ℝ, 0 < x → ch07PochConverges k x ∧ 0 < ch07Product k χ x) ∧
    ∀ N : ℕ, 1 ≤ N →
      (fun x : ℝ => ch07OddG k χ x -
        ∑ n ∈ Finset.Icc 1 N, ch07Coefficient k χ (2 * n) * x ^ (2 * n))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ (2 * N)) := by sorry
end RamanujanLostNotebook.PartI
