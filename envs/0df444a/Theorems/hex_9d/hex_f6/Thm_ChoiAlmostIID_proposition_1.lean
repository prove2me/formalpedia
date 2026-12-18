-- Prove2me | Theorems.hex_9d.hex_f6.Thm_ChoiAlmostIID_proposition_1
-- name    : ChoiAlmostIID.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:18.278955+00:00
-- url     : https://prove2.me/theorems/9df685c0-982d-517a-b7c8-55d85b946e8c
-- title:
--   Proposition 1 (operator characterization of Choi-almost-iid channels), Eqs. (22)-(25)
-- statement:
--   Let $\Phi\in\mathrm{CPTP}(A,B)$, $n\ge1$, $0\le r\le n$ and $\mathcal N\in\mathrm{CPTP}(A^n,B^n)$. Then $\mathcal N$ is $(n\ r)$-Choi-almost-iid along $\Phi$ if and only if there exist a system $E$, a Stinespring isometry $V_\Phi\in\mathcal L(A,BE)$ for $\Phi$ ($V_\Phi^\dagger V_\Phi=1$, $\Phi(X)=\mathrm{Tr}_E V_\Phi XV_\Phi^\dagger$) and an extension channel $\mathcal N_{A^n\to B^nE^n}$ of $\mathcal N$ ($\mathrm{Tr}_{E^n}\circ\mathcal N_{A^n\to B^nE^n}=\mathcal N$) such that (i) $\mathcal N_{A^n\to B^nE^n}$ is permutation covariant, $\mathcal N_{A^n\to B^nE^n}(U^\pi_{A^n}X(U^\pi_{A^n})^\dagger)=U^\pi_{B^nE^n}\mathcal N_{A^n\to B^nE^n}(X)(U^\pi_{B^nE^n})^\dagger$ for every $\pi\in S_n$ and $X$ (23), $U^\pi_{B^nE^n}$ permuting the composite sites $B_iE_i$; (ii) there are a positive semidefinite unit-trace matrix $\beta=(\beta_{tt'})$ and an orthonormal basis $\{K_t\}$ of $\operatorname{span}\mathcal K(A^n\to B^nE^n,V_\Phi^{\otimes(n-r)})$ with $\sum_{t,t'}\beta_{tt'}K_{t'}^\dagger K_t=1_{A^n}$ (24) and $\mathcal N_{A^n\to B^nE^n}(X)=\sum_{t,t'}\beta_{tt'}K_tXK_{t'}^\dagger$ for all $X$ (25). Moreover, the basis can be chosen with $K_t\in\mathcal K(A^n\to B^nE^n,V_\Phi^{\otimes(n-r)})$ for all $t$. In Lean: the forward implication delivers (i), (ii) and the Moreover clause; the backward implication assumes (i) and (ii) only.
--
--   Differences from the source:
--   - encoding: finite-dimensional (nonzero) Hilbert spaces A, B, E and their n-fold tensor products → C^a for a finite nonempty index type a; A^n indexed by Fin n -> a; composite sites (BE)^n by Fin n -> b x e; reason: Lean convention; nonzero dimension is presupposed by |Omega>, J(.) and <.,.>_nHS (Section 2), so only undefined cases are excluded
--   - encoding: channels: completely positive trace-preserving linear maps → maps with a finite Choi-Kraus decomposition (the published WildeQIT.QChannel); reason: Choi-Kraus theorem: in finite dimension these are exactly the CPTP maps
--   - encoding: B^nE^n (resp. C^nA prime^n) with the site-wise grouping fixed by the paper → the composite-site system Fin n -> b x e (resp. Fin n -> c x a); Tr_{E^n} sums the e-coordinates; reason: the paper itself identifies (BE)^n with B^nE^n site by site (pp. 6, 9); same instances
-- source:
--   arXiv:2610.00442v1, Proposition 1, p. 9

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Proposition 1, Eqs. (22)-(25), p. 9 (operator characterization of Choi-almost-iid channels):
for `Φ ∈ CPTP(A, B)`, `n ≥ 1`, `0 ≤ r ≤ n` and `𝒩 ∈ CPTP(A^n, B^n)`, `𝒩` is
`(n r)`-Choi-almost-iid along `Φ` iff there exist a system `E`, a Stinespring isometry
`V_Φ ∈ ℒ(A, BE)` for `Φ` and an extension channel `𝒩_{A^n → B^nE^n}` of `𝒩` such that
(i) it is permutation covariant (23), and
(ii) there are a PSD unit-trace `β = (β_{tt'})` and an `⟨·,·⟩_nHS`-orthonormal basis `{K_t}` of
`span 𝒦(A^n → B^nE^n, V_Φ^{⊗(n−r)})` with `Σ β_{tt'} K_{t'}† K_t = 1` (24) and
`𝒩_{A^n → B^nE^n}(X) = Σ β_{tt'} K_t X K_{t'}†` (25).
Moreover (forward direction) the basis can be chosen with every `K_t ∈ 𝒦`.
`B^nE^n` is the composite-site system `(BE)^n` (`Fin n → b × E`). -/
theorem proposition_1 {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ)
    (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) (N : SupOp (Fin n → a) (Fin n → b)) (hN : IsCPTP N) :
    (IsChoiAlmostIID n r Φ N →
      ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (VΦ : Matrix (b × E) a ℂ)
        (Next : SupOp (Fin n → a) (Fin n → b × E)),
        IsStinespring Φ VΦ ∧ IsCPTP Next ∧ IsChannelExtension Next N ∧ IsPermCovariant Next ∧
        ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (β : Matrix T T ℂ)
          (K : T → Matrix (Fin n → b × E) (Fin n → a) ℂ),
          β.PosSemidef ∧ β.trace = 1 ∧
          IsNHSOrthonormalBasis K (Submodule.span ℂ (opDefectSet n (n - r) VΦ)) ∧
          ∑ t, ∑ t', β t t' • ((K t')ᴴ * K t) = 1 ∧
          (∀ X, Next X = ∑ t, ∑ t', β t t' • (K t * X * (K t')ᴴ)) ∧
          (∀ t, K t ∈ opDefectSet n (n - r) VΦ)) ∧
    ((∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (VΦ : Matrix (b × E) a ℂ)
        (Next : SupOp (Fin n → a) (Fin n → b × E)),
        IsStinespring Φ VΦ ∧ IsCPTP Next ∧ IsChannelExtension Next N ∧ IsPermCovariant Next ∧
        ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (β : Matrix T T ℂ)
          (K : T → Matrix (Fin n → b × E) (Fin n → a) ℂ),
          β.PosSemidef ∧ β.trace = 1 ∧
          IsNHSOrthonormalBasis K (Submodule.span ℂ (opDefectSet n (n - r) VΦ)) ∧
          ∑ t, ∑ t', β t t' • ((K t')ᴴ * K t) = 1 ∧
          (∀ X, Next X = ∑ t, ∑ t', β t t' • (K t * X * (K t')ᴴ))) →
      IsChoiAlmostIID n r Φ N) := by sorry

end ChoiAlmostIID
