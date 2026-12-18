-- Prove2me | Theorems.hex_d0.hex_b6.Thm_ChoiAlmostIID_lemma_3
-- name    : ChoiAlmostIID.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:56.04598+00:00
-- url     : https://prove2.me/theorems/d0b60bdb-6636-5324-8a7c-699d0f56e5d6
-- title:
--   Lemma 3 (stability under block coding), Eqs. (144)-(145)
-- statement:
--   Let $\Phi\in\mathrm{CPTP}(A,B)$, $\mathcal E\in\mathrm{CPTP}(Q,A^k)$, $\mathcal D\in\mathrm{CPTP}(B^k,Q)$ and $\Lambda=\mathcal D\circ\Phi^{\otimes k}\circ\mathcal E\in\mathrm{CPTP}(Q,Q)$. Let $n=mk+s$ with $0\le s<k$ and $m\ge1$, let $\mathcal N^{(n)}$ be an $(n\ r)$-Choi-almost-iid channel along $\Phi$ with $r\le m$, and fix a pure state $\varphi_A=|\varphi\rangle\langle\varphi|$. Then the induced channel
--   $$\mathcal M^{(m)}(\rho)=\mathcal D^{\otimes m}\big[\mathrm{Tr}_{B^s}\mathcal N^{(n)}(\mathcal E^{\otimes m}(\rho)\otimes\varphi_A^{\otimes s})\big],$$
--   where $B^s$ are the final $s$ output systems (discarded), is $(m\ r)$-Choi-almost-iid along $\Lambda$. The $n$ sites are grouped as $m$ consecutive blocks of $k$ sites followed by the $s$ padding sites.
--
--   Differences from the source:
--   - encoding: finite-dimensional (nonzero) Hilbert spaces A, B, E and their n-fold tensor products → C^a for a finite nonempty index type a; A^n indexed by Fin n -> a; composite sites (BE)^n by Fin n -> b x e; reason: Lean convention; nonzero dimension is presupposed by |Omega>, J(.) and <.,.>_nHS (Section 2), so only undefined cases are excluded
--   - encoding: channels: completely positive trace-preserving linear maps → maps with a finite Choi-Kraus decomposition (the published WildeQIT.QChannel); reason: Choi-Kraus theorem: in finite dimension these are exactly the CPTP maps
--   - encoding: n = mk + s, r <= m (m unrestricted) → additionally m >= 1; reason: Definitions 1-2 are stated for n >= 1, so an (m r)-Choi-almost-iid channel with m = 0 is undefined; excluded case m = 0 only (Theorem 2 uses m = floor(n/k) -> infinity)
--   - encoding: E^(m)(rho) tensor phi_A^(s) placed on A^n, Tr over the final s outputs → the fixed grouping Fin n = (Fin m x Fin k) + Fin s, block i on positions ik, ..., ik + k - 1, padding last; reason: the paper places the s padding systems last; blocks of consecutive positions are the natural reading of "m blocks of size k"
-- source:
--   arXiv:2610.00442v1, Lemma 3, p. 26

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID
import Definitions.hex_22.hex_8c.Def_ChoiAlmostIID_Constructions

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Lemma 3, Eqs. (144)-(145), p. 26 (stability under block coding): for `Φ ∈ CPTP(A, B)`,
`ℰ ∈ CPTP(Q, A^k)`, `𝒟 ∈ CPTP(B^k, Q)`, `Λ = 𝒟 ∘ Φ^{⊗k} ∘ ℰ`, `n = m k + s` with `0 ≤ s < k`,
an `(n r)`-Choi-almost-iid channel `𝒩^{(n)}` along `Φ` with `r ≤ m`, and a pure state `φ_A`, the
induced channel `ℳ^{(m)}(ρ) = 𝒟^{⊗m}[Tr_{B^s} 𝒩^{(n)}(ℰ^{⊗m}(ρ) ⊗ φ_A^{⊗s})]` is
`(m r)`-Choi-almost-iid along `Λ` (blocks are consecutive, the padding sites are the last `s`). -/
theorem lemma_3 {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] {q : Type} [Fintype q] [DecidableEq q]
    [Nonempty q] (Φ : SupOp a b) (hΦ : IsCPTP Φ) (k : ℕ) (E : SupOp q (Fin k → a)) (hE : IsCPTP E)
    (D : SupOp (Fin k → b) q) (hD : IsCPTP D) (n m s r : ℕ) (hm : 1 ≤ m) (hs : s < k)
    (hnms : n = m * k + s) (hrm : r ≤ m) (N : SupOp (Fin n → a) (Fin n → b))
    (hN : IsChoiAlmostIID n r Φ N) (φ : a → ℂ) (hφ : IsUnitVec φ) :
    IsChoiAlmostIID m r (fun X => D (tensorPowMap Φ k (E X)))
      (blockChannel hnms E D N φ) := by sorry

end ChoiAlmostIID
