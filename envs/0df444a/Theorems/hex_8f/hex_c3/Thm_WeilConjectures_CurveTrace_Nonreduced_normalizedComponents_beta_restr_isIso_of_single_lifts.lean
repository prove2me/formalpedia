-- Prove2me | Theorems.hex_8f.hex_c3.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponents_beta_restr_isIso_of_single_lifts
-- name    : WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_beta_restr_isIso_of_single_lifts
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:46.132241+00:00
-- url     : https://prove2.me/theorems/8fc3185b-dc31-5490-a8ef-fd032e0b9148
-- title:
--   The comparison with the normalized components is an isomorphism over points with a single geometric lift
-- statement:
--   Let $k$ be algebraically closed, $N$ normalized components (finitely many), $n\ge1$ invertible and $U\subset P_{\mathrm{red}}$ open. If every geometric point $s$ of $U$ has exactly one lift to exactly one $N_i$ (the geometric fibres `FibPt` of the other $N_r$ being empty), then the restriction to $U$ of $(\beta_r)_r:\mu_n\to\bigoplus_rN_{r*}\mu_n$ is an isomorphism.
--   `NormalizedComponents j p` is a choice, for each irreducible component $i$ of $X$, of an integral curve $N_i$ with a finite map $N_i\to P_{\mathrm{red}}$ (its normalization); `betaMu (N.map i) n` is the comparison $\mu_{P_{\mathrm{red}},n}\to(N_i\to P_{\mathrm{red}})_*\mu_{N_i,n}$ and `componentDegree` the resulting degree $H^2(P_{\mathrm{red}},\mu_n)\to H^2(N_i,\mu_n)\cong\mathbb Z/n$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.55.2 (tag 03QP), p. 83; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.29.10 (tag 03PU), p. 38; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.2, p. 306. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open GrothendieckTopology
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_beta_restr_isIso_of_single_lifts
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    [Fintype (irreducibleComponents X)] (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (U : (reduction P).Opens)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ U.toScheme),
      ∃ (i : irreducibleComponents X) (t : FibPt (N.map i) (s ≫ U.ι)),
        (∀ v : FibPt (N.map i) (s ≫ U.ι), v = t) ∧
        ∀ r, r ≠ i → IsEmpty (FibPt (N.map r) (s ≫ U.ι))) :
    IsIso ((restr U.ι).map (biproduct.lift (fun r => betaMu (N.map r) n))) := by sorry
