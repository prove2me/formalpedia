-- Prove2me | Theorems.hex_d1.hex_99.Thm_AffineSelectorPropagation_propagation_iff_independent_selectors
-- name    : AffineSelectorPropagation.propagation_iff_independent_selectors
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T13:27:45.795616+00:00
-- url     : https://prove2.me/theorems/d1998a7f-651a-5e23-aefb-49d44f3d5fce
-- title:
--   Affine propagation and self-bit-independent selector identities
-- statement:
--   For each j among finitely many affine F₂ row pairs h_{j0}, h_{j1} in x₁,…,x_n, put d_j=h_{j0}+h_{j1} and h_j(x,t)=h_{j0}(x)+t_j d_j(x). Start with the zero affine-row span. A row j may be added once d_j is already in the current span; adding it enlarges the span by h_{j0}. The open claim states that some legal insertion order reaches the constant row 1 if and only if there are F₂[t]-polynomials λ_j that are multilinear in every selection variable, independent of their own t_j, and satisfy Σ_j λ_j(t)h_j(x,t)=1 as a formal polynomial identity in x and t. It additionally asserts the equivalent order-independent form: every legal insertion order that cannot be extended has 1 in its final span. Fixed choices are included by making the corresponding row pair equal. This statement concerns the supplied finite affine pairs and the formal self-bit-independent selector model; it does not assert a general IPS lower bound, the parameterized branch theorem, or originality. No proof is submitted.
-- source:
--   Research candidate P06:continuation:20261128T145030Z:selector-self-dependence, Theorem A; fixed source commit ebb73b45440d942cd7b502b0edee1edd3120eb4b; research-archive/math-seats/live/2026-11-28/P06-continuation-20261129-selector-self-dependence.md.

import Definitions.hex_d6.hex_ef.Def_Def_AffineSelectorPropagation

theorem AffineSelectorPropagation.propagation_iff_independent_selectors : AffineSelectorPropagation.FullStatement := by sorry
