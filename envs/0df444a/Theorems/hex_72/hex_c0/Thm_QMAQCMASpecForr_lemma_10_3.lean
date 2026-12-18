-- Prove2me | Theorems.hex_72.hex_c0.Thm_QMAQCMASpecForr_lemma_10_3
-- name    : QMAQCMASpecForr.lemma_10_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:12.759458+00:00
-- url     : https://prove2.me/theorems/72c05204-d0df-5dc2-af03-09127b2a016e
-- title:
--   Lemma 10.3 (corrected: r ≥ 1, v ≥ 4, ℓ ≥ 2v and eq. (70) added) (p. 44): number operators on quasi-even condensates
-- statement:
--   For distinct $z_1,\dots,z_v\in\{0,1\}^n$: $\|\mathrm{QEC}_{(r,v/4)}\,\hat n_{z_1}\cdots\hat n_{z_v}\,\mathrm{QEC}_{(r,v/4)}\|_{op}\le2\big(\frac{4v(r^3+vr^2)\sqrt\ell}{2^{n/4}}\big)^v$ (59), under the conditions the proof uses: $r\ge1$, $v\ge4$, $\ell\ge2v$ and $\sqrt{2^{n+1}/\ell}\,(r+1+v/2+v/4)\ge2$ (eq. (70) with $o=v/4$). The printed lemma (without these conditions) is false; see the Differences.
--
--   Differences from the source:
--   - correction: for all r, v, l (no conditions) → r >= 1, v >= 4, l >= 2v and sqrt(2^{n+1}/l)(r + 1 + 3v/4) >= 2; reason: counterexample to the printed form: n = 1, l = 10^4, r = 1, v = 1: QEC_(1,1/4) contains |l, 0>, <l,0|n_z|l,0> = l/2^n = 5000 > 2*8*100/2^{1/4} ≈ 1345; also r = 0 makes the bound 0 although <l,0|n_z|l,0> > 0. The proof silently uses (70) (p. 46), 3v/4 + 1 <= v (v >= 4), r^{3/2} <= r^2 (r >= 1) and l >= 2d (Claim 10.4). Excluded cases: l > 2^{n-1}(r + 1 + 3v/4)^2, v < 4, r = 0, l < 2v
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
-- source:
--   arXiv:2511.09551v2, Lemma 10.3, p. 44

import Mathlib
import Definitions.hex_af.hex_0b.Def_QMAQCMASpecForr_Boson

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 10.3 (corrected: hypotheses `r ≥ 1`, `v ≥ 4`, `ℓ ≥ 2v` and eq. (70) added)**
(arXiv:2511.09551v2, p. 44). For distinct `z₁, …, z_v ∈ {0,1}^n`,
`‖QEC_(r,v/4) · n̂_{z₁} ⋯ n̂_{z_v} · QEC_(r,v/4)‖_op ≤ 2(4v(r³ + vr²)√ℓ / 2^{n/4})^v` (59), under
the conditions the proof uses: `r ≥ 1`, `v ≥ 4`, `ℓ ≥ 2v` and
`√(2^{n+1}/ℓ)(r + 1 + v/2 + v/4) ≥ 2` (eq. (70) with `o = v/4`). -/
theorem lemma_10_3 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (r v : ℕ) (hr : 1 ≤ r) (hv : 4 ≤ v)
    (hℓv : 2 * v ≤ ℓ)
    (h70 : 2 ≤ Real.sqrt ((2 : ℝ) ^ (n + 1) / ℓ) * ((r : ℝ) + 1 + (v : ℝ) / 2 + (v : ℝ) / 4))
    (z : Fin v → Cube n) (hz : Function.Injective z) :
    opNorm (QEC (ℓ := ℓ) (r : ℝ) ((v : ℝ) / 4) * nPprod z * QEC (r : ℝ) ((v : ℝ) / 4)) ≤
      2 * (4 * (v : ℝ) * ((r : ℝ) ^ 3 + (v : ℝ) * (r : ℝ) ^ 2) * Real.sqrt ℓ /
        (2 : ℝ) ^ ((n : ℝ) / 4)) ^ v := by sorry

end QMAQCMASpecForr
