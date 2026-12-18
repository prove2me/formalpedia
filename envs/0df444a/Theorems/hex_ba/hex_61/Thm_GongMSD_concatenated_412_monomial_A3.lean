-- Prove2me | Theorems.hex_ba.hex_61.Thm_GongMSD_concatenated_412_monomial_A3
-- name    : GongMSD.concatenated_412_monomial_A3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:52.52331+00:00
-- url     : https://prove2.me/theorems/ba61d62a-bb24-5023-980f-8b3ea72d7e7c
-- title:
--   App. A.3 — the $m$-fold concatenated $[[4,1,2]]_4$ code is the decreasing monomial code on $\mathbb F_4^m$ with $d_X=3^m$, $d_Z=2^m$
-- statement:
--   For every $m\ge1$, the $m$-fold concatenation of the $[[4,1,2]]_4$ code (68) — the last concatenation step encodes each qudit $\gamma$ of the outer code into $\gamma\cdot(0,1,\omega,\omega^2)$, with stabilizers the outer stabilizers so encoded plus $1_4$ on every block — with coordinates the points of $\mathbb F_4^m$ (block $(x_1,\dots,x_{m-1})$, position $x_m$) has X logical $\mathrm{ev}(x_1\cdots x_m)$ and X-stabilizer space spanned by the monomials $x^e$ ($e_i\le3$) below $x_1\cdots x_m$ in the lexicographic order $x_m\succ\dots\succ x_1$; its Z-stabilizer space $\mathcal G^\perp$ is spanned by the monomials below $x_1^2\cdots x_m^2$ and $\mathrm{ev}(x_1^2\cdots x_m^2)$ is a Z logical; and $d_X=3^m$, $d_Z=2^m$.
--
--   Differences from the source:
--   - reading: "can be interpreted as a monomial code" → equality of the logical row and of the stabilizer spaces under the identification of coordinates with $\mathbb F_4^m$; reason: the paper's induction proves exactly these equalities
--   - encoding: $[[4^m,1,d_X=3^m/d_Z=2^m]]_4$ → X- and Z-distances of the pair (span of logical and stabilizers, stabilizers); reason: same quantities
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Concatenated [[4,1,2]]_4 code as a decreasing monomial code (App. A.3, PDF 60-61), p. 60

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Concatenated `[[4,1,2]]_4` code as a decreasing monomial code** (arXiv:2608.09727v1, App. A.3,
pp. 60-61). For every `m ≥ 1`, the `m`-fold concatenation of the `[[4,1,2]]_4` code (68), with
coordinates the points of `F_4^m`, has X logical `ev(x_1⋯x_m)` and X-stabilizer space spanned by the
monomials below `x_1⋯x_m` in the lexicographic order `x_m ≻ ⋯ ≻ x_1`; its Z-stabilizer space `𝒢^⊥` is
spanned by the monomials below `x_1²⋯x_m²`, with Z logical `ev(x_1²⋯x_m²)`; and its distances are
`d_X = 3^m`, `d_Z = 2^m`. -/
theorem concatenated_412_monomial_A3 (m : ℕ) (hm : 1 ≤ m) :
    let L : Submodule (BinField 2) ((Fin m → BinField 2) → BinField 2) :=
      concatStab m ⊔ Submodule.span (BinField 2) {concatLogical m}
    let mons : (Fin m → ℕ) → Submodule (BinField 2) ((Fin m → BinField 2) → BinField 2) :=
      fun top => Submodule.span (BinField 2)
        {f | ∃ e : Fin m → ℕ, (∀ i, e i ≤ 3) ∧ LexLt e top ∧ f = evMonVec e}
    concatLogical (F := BinField 2) m = evMonVec (fun _ => 1) ∧
      concatStab (F := BinField 2) m = mons (fun _ => 1) ∧
      orthSpace L = mons (fun _ => 2) ∧
      (IsOrthTo (evMonVec (F := BinField 2) fun _ => 2) (concatStab m) ∧
        ¬ IsOrthTo (evMonVec (F := BinField 2) fun _ => 2) L) ∧
      xDistanceOf L (concatStab m) = 3 ^ m ∧ zDistanceOf L (concatStab m) = 2 ^ m := by sorry

end GongMSD
