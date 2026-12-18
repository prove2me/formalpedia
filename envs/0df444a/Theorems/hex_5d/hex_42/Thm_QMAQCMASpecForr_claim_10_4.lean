-- Prove2me | Theorems.hex_5d.hex_42.Thm_QMAQCMASpecForr_claim_10_4
-- name    : QMAQCMASpecForr.claim_10_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:57.479153+00:00
-- url     : https://prove2.me/theorems/5d4232ee-2127-5277-b3c4-11b875ab5e78
-- title:
--   Claim 10.4 (corrected: r ≥ 1 unless v = 0 or v > ℓ) (proof of Lemma 10.3) (p. 45): entries of n̂_{z₁}⋯n̂_{z_v} between quasi-even condensates
-- statement:
--   For $r\ge1$ (or $v=0$, or $v>\ell$), two $(r,o)$-quasi-even condensate tuples $u,w$ with $|u-w|=2d$ and $\ell\ge2d$, and distinct $z_1,\dots,z_v$: $|\langle u|\hat n_{z_1}\cdots\hat n_{z_v}|w\rangle|\le\frac{v!(2r)^{v+d/2}\ell^{v-d/2}}{2^{nv}}$ if $d\le v$, and $=0$ if $d>v$ (67).
--
--   Differences from the source:
--   - correction: all (r, o)-quasi-even condensate tuples, r >= 0 → r >= 1 or v = 0 or v > l; reason: counterexample at r = 0: u = w = |l, 0, …, 0> (momentum), v = 1, d = 0: <u|n_z|u> = l/2^n > 0 while the bound is 1!(2*0)^1 l/2^n = 0; at r = 0 the entry is the falling factorial l(l-1)…(l-v+1)/2^{nv}, positive exactly when 1 <= v <= l, so only those cases are excluded (v = 0 gives 1 <= 1, v > l gives 0); Lemma 10.3 is applied with r = c(vt)^{10} >= 1
--   - reading: |u - w| → the l^1 distance sum_x |u_x - w_x|; reason: the distance between Fock tuples in (66)
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
-- source:
--   arXiv:2511.09551v2, Claim 10.4 (proof of Lemma 10.3), p. 45

import Mathlib
import Definitions.hex_af.hex_0b.Def_QMAQCMASpecForr_Boson

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Claim 10.4 (corrected: `r ≥ 1` unless `v = 0` or `v > ℓ`)** (proof of Lemma 10.3; arXiv:2511.09551v2, p. 45). For two
`(r, o)`-quasi-even condensate tuples `u, w` with `|u − w| = 2d` and `ℓ ≥ 2d`, and distinct
`z₁, …, z_v`: `|⟨u|n̂_{z₁} ⋯ n̂_{z_v}|w⟩| ≤ v!(2r)^{v+d/2} ℓ^{v−d/2} / 2^{nv}` if `d ≤ v`, and
`= 0` if `d > v` (67). -/
theorem claim_10_4 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (r : ℕ) (o : ℝ)
    (v d : ℕ) (hr : 1 ≤ r ∨ v = 0 ∨ ℓ < v) (u w : Fock n ℓ) (hu : IsQEC r o u) (hw : IsQEC r o w) (hd : l1dist u w = 2 * d)
    (hℓd : 2 * d ≤ ℓ) (z : Fin v → Cube n) (hz : Function.Injective z) :
    (d ≤ v → ‖entry (nPprod z) u w‖ ≤
        (v.factorial : ℝ) * (2 * (r : ℝ)) ^ ((v : ℝ) + (d : ℝ) / 2) *
          (ℓ : ℝ) ^ ((v : ℝ) - (d : ℝ) / 2) / (2 : ℝ) ^ (n * v)) ∧
      (v < d → entry (nPprod z) u w = 0) := by sorry

end QMAQCMASpecForr
