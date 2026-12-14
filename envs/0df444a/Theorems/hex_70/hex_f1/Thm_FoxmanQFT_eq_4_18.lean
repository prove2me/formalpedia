-- Prove2me | Theorems.hex_70.hex_f1.Thm_FoxmanQFT_eq_4_18
-- name    : FoxmanQFT.eq_4_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:17.5517+00:00
-- url     : https://prove2.me/theorems/70f1e84a-2aaf-5805-bcb3-5338a823cb93
-- title:
--   Eq. (4.18) — scaled basis elements have Schur norm $d^n$
-- statement:
--   For every $A\in\{P_n(d),P_{n-1/2}(d),B_n(d),B_{r,s}(d)\}$ with $d$ in the semisimple range and every element $a=d^{(n-\mathrm{cc}(D))/2}D$ of the scaled diagram basis $\mathcal B(A)$,
--   $$\langle a,a\rangle^{\mathrm{op}}_{\mathbf S}=d^{\,n}.$$
--   This normalization is the reason for the rescaling (4.10).
--
--   Differences from the source: none.
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Eq. (4.18), p. 28

import Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams

namespace FoxmanQFT

open SemisimpleQFT

/-- Eq. (4.18) (arXiv:2605.05337v2, p. 28): for every
`A ∈ {P_n(d), P_{n-1/2}(d), B_n(d), B_{r,s}(d)}` (with `d` in the semisimple range), every element
`a = d^{(n - cc(D))/2} D` of the scaled diagram basis `B(A)` has Schur norm `⟨a, a⟩^op_S = d^n`. -/
theorem eq_4_18 {n d : ℕ} {S : Set (Diagram n)} (hS : IsStdFamily n d S) (D : S) :
    schurInner d ((diagBasis S d).vec D).1 ((diagBasis S d).vec D).1 = (d : ℂ) ^ n := by sorry

end FoxmanQFT
