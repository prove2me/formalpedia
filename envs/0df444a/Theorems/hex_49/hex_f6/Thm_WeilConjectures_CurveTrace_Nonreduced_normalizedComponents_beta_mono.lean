-- Prove2me | Theorems.hex_49.hex_f6.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponents_beta_mono
-- name    : WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_beta_mono
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:44.590897+00:00
-- url     : https://prove2.me/theorems/49f6d448-5bfb-5ae4-bd43-83a47f6d5cf2
-- title:
--   The comparison of $\mu_n$ with the pushforwards from the normalized components is a monomorphism
-- statement:
--   Let $k$ be algebraically closed, $N$ normalized components for $(j,p)$ with $j$ of dense image (finitely many components), and $n\ge1$ invertible. Then $(\beta_i)_i:\mu_{P_{\mathrm{red}},n}\to\bigoplus_iN_{i*}\mu_{N_i,n}$ is a monomorphism of étale sheaves.
--   `NormalizedComponents j p` is a choice, for each irreducible component $i$ of $X$, of an integral curve $N_i$ with a finite map $N_i\to P_{\mathrm{red}}$ (its normalization); `betaMu (N.map i) n` is the comparison $\mu_{P_{\mathrm{red}},n}\to(N_i\to P_{\mathrm{red}})_*\mu_{N_i,n}$ and `componentDegree` the resulting degree $H^2(P_{\mathrm{red}},\mu_n)\to H^2(N_i,\mu_n)\cong\mathbb Z/n$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. IX, Corollary 4.7, p. 24; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.2, p. 306; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.55.5 (tag 035Q), p. 143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_beta_mono
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    [Fintype (irreducibleComponents X)] (hDense : DenseRange j)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    Mono (biproduct.lift (fun i => betaMu (N.map i) n)) := by sorry
