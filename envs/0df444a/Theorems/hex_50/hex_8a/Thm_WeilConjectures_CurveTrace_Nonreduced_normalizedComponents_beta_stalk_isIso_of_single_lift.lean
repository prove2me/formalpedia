-- Prove2me | Theorems.hex_50.hex_8a.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponents_beta_stalk_isIso_of_single_lift
-- name    : WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_beta_stalk_isIso_of_single_lift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:44.616303+00:00
-- url     : https://prove2.me/theorems/508a2bc3-9bd1-5ab2-85df-15a5fb296688
-- title:
--   The comparison with the normalized components is an isomorphism on the stalk at a point with a single lift
-- statement:
--   Let $k$ be algebraically closed, $N$ normalized components (finitely many), $n\ge1$ invertible and $s$ a geometric point of $P_{\mathrm{red}}$ with exactly one lift $t$ to $N_i$ and no lift to the other $N_r$. Then the stalk at $s$ of $(\beta_r)_r$ is an isomorphism.
--   `NormalizedComponents j p` is a choice, for each irreducible component $i$ of $X$, of an integral curve $N_i$ with a finite map $N_i\to P_{\mathrm{red}}$ (its normalization); `betaMu (N.map i) n` is the comparison $\mu_{P_{\mathrm{red}},n}\to(N_i\to P_{\mathrm{red}})_*\mu_{N_i,n}$ and `componentDegree` the resulting degree $H^2(P_{\mathrm{red}},\mu_n)\to H^2(N_i,\mu_n)\cong\mathbb Z/n$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.55.2 (tag 03QP), p. 83; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.2, p. 306. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open GrothendieckTopology
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_beta_stalk_isIso_of_single_lift
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    [Fintype (irreducibleComponents X)] (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ reduction P)
    (i : irreducibleComponents X) (t : FibPt (N.map i) s)
    (ht : ∀ v : FibPt (N.map i) s, v = t)
    (hz : ∀ r, r ≠ i → IsEmpty (FibPt (N.map r) s)) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1}).map
      (biproduct.lift (fun r => betaMu (N.map r) n))) := by sorry
