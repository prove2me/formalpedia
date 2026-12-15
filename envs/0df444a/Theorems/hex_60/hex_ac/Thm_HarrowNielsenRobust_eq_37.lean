-- Prove2me | Theorems.hex_60.hex_ac.Thm_HarrowNielsenRobust_eq_37
-- name    : HarrowNielsenRobust.eq_37
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:51.001031+00:00
-- url     : https://prove2.me/theorems/60ac777e-76fc-5c80-b565-003bcb2b507f
-- title:
--   Eq. (37) — separable gates and qudit permutations are in SP; SP is convex and closed under composition
-- statement:
--   For gates on $k$ qudits of dimension $d$, with separability taken with respect to the cut into the $k$ qudits: every separable gate is in SP; every permutation of the qudits (for example swap) is in SP; SP is convex and closed under composition; hence
--   $$\mathrm{SP}\supseteq\operatorname{Hull}\{\mathcal E\circ\mathcal P:\mathcal E\text{ separable and }\mathcal P\text{ a permutation}\}.\qquad(37)$$
--
--   Differences from the source:
--   - reading: "gates operating on multiple qudits", separability unspecified → k qudits of a common dimension d, separability for the cut 1 : 2 : … : k (IsSepOpMulti, IsSeparableOpMulti); reason: a permutation of qudits needs equal local dimensions; the multipartite cut notation is that of p. 3 and p. 8
--   - encoding: SP convex; SP ⊇ Hull{…} → closed under two-point convex combinations; contains every finite convex combination Σ_i w_i (E_i ∘ P_{π_i}); reason: the convex hull is the set of finite convex combinations
--   - encoding: k qudits of dimension d → index type Fin k → Fin d; reason: the tensor product of k copies of ℂ^d
-- source:
--   arXiv:quant-ph/0301108v1, Eq. (37), p. 7

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic
import Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Eq. (37), arXiv:quant-ph/0301108v1, p. 7. For gates on `k` qudits of dimension `d` and
separability with respect to the cut into the `k` qudits: every separable gate is in `SP`; every
permutation of the qudits is in `SP`; `SP` is convex and closed under composition; hence every
convex combination of gates `E ∘ P` with `E` separable and `P` a permutation is in `SP`. -/
theorem eq_37 (k d : ℕ) :
    (∀ E : MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ, IsChannel E →
      IsSeparableOpMulti (c := fun _ => Fin d) E → IsSPMulti (c := fun _ => Fin d) E) ∧
    (∀ π : Equiv.Perm (Fin k), IsSPMulti (c := fun _ => Fin d) (adU (permMat (Fin d) π))) ∧
    (∀ E F : MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ,
      IsSPMulti (c := fun _ => Fin d) E → IsSPMulti (c := fun _ => Fin d) F →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        IsSPMulti (c := fun _ => Fin d) (((t : ℝ) : ℂ) • E + ((1 - t : ℝ) : ℂ) • F)) ∧
    (∀ E F : MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ,
      IsSPMulti (c := fun _ => Fin d) E → IsSPMulti (c := fun _ => Fin d) F →
        IsSPMulti (c := fun _ => Fin d) (E ∘ₗ F)) ∧
    (∀ (N : ℕ) (w : Fin N → ℝ) (E : Fin N → MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ)
      (π : Fin N → Equiv.Perm (Fin k)), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∀ i, IsChannel (E i) ∧ IsSeparableOpMulti (c := fun _ => Fin d) (E i)) →
      IsSPMulti (c := fun _ => Fin d)
        (∑ i, ((w i : ℝ) : ℂ) • (E i ∘ₗ adU (permMat (Fin d) (π i))))) := by sorry

end HarrowNielsenRobust
