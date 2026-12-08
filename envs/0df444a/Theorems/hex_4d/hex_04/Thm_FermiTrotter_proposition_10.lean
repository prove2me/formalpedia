-- Prove2me | Theorems.hex_4d.hex_04.Thm_FermiTrotter_proposition_10
-- name    : FermiTrotter.proposition_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:02.774134+00:00
-- url     : https://prove2.me/theorems/4d044484-e27e-5d48-861e-d0b631d772eb
-- title:
--   Proposition 10 (corrected: $\|C_{x,y}\|_\eta$ in (84) read $\|C_{x,z}\|_\eta$) — seminorm bounds (83), (84) for chains and subchains
-- statement:
--   Let $1\le\eta\le n$ and let $\tau,\nu$ be complex $n\times n$ matrices. Consider rows $x=1,\dots,q$ ($q\ge1$) of factor families $B_{x,y}(j_x)$ and $C_{x,z}(k_x)$, all number-preserving. The fermionic chain $X$ of (79) satisfies
--   $$\|X\|_\eta\le\|\tau\|^q\eta\prod_{x=1}^q\Big(\prod_y\max_{j_x}\|B_{x,y}\|_{\eta-1}\prod_z\max_{k_x}\|C_{x,z}\|_{\eta-1}\Big)\quad(83).$$
--   Every fermionic subchain of the form (80) satisfies
--   $$\|B\|_\eta\le\|\tau\|^{q'}\|\nu\|_{\max}\eta\prod_{x'}\Big(\prod_{y'}\max_{j'_{x'}}\|B'_{x',y'}\|_{\eta-1}\prod_{z'}\max_{k'_{x'}}\|C'_{x',z'}\|_{\eta-1}\Big)\quad(84).$$
--   This holds for each of the four link coefficients, at any position $x'_0\le q'$, and for every value of the outer index.
--
--   Differences from the source:
--   - correction: ‖C_{x,y}‖_η ≤ … in the second line of (84) → ‖C_{x,z}‖_η ≤ … (the bound is the same form for every subchain, B or C); reason: typo: C-factors are indexed by z in (79)–(80); the first line of (84) and the proof (p. 26) treat B and C identically
--   - generalization: the factors B_{x,y}, C_{x,z} of the chains of Proposition 9 (N-sums, ν_{ii}I, subchains) → arbitrary families of number-preserving operators; reason: the proof (85)–(97) uses only that the factors are number-preserving (Lemma 3 and Proposition 4.3); Proposition 9 shows its factors are
--   - generalization: (83)–(84) for the coefficient matrices τ, ν of an interacting-electronic Hamiltonian (Hermitian) → arbitrary complex τ, ν ∈ ℂ^{n×n}; reason: the statement is algebraic: the proof uses only τ†τ (Hermitian, norm ‖τ‖²) and |ν_{lm}| ≤ ‖ν‖_max; Hermitian τ, ν are a special case
--   - encoding: ‖·‖_{η−1} in (83)–(84) → hypothesis 1 ≤ η; reason: the (η−1)-seminorm is undefined at η = 0; nothing else is excluded
--   - reading: max_{j_x} ‖B_{x,y}‖_{η−1} → ⨆ over the single index the factor depends on (footnote 9); reason: see Proposition 9
--   - encoding: max over the η-electron manifold (Eq. (33)) → real supremum ⨆ over the unit vectors of the η-electron subspace; reason: bounded and attained on the compact unit sphere when 0 ≤ η ≤ n, so it is the same maximum
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 10 (p. 24)

import Mathlib
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
import Definitions.hex_d4.hex_56.Def_FermiTrotter_Chains

open scoped Matrix ComplexOrder

namespace FermiTrotter

/-- **Proposition 10** (fermionic seminorm of fermionic chain and subchain, p. 24–25). Let
`1 ≤ η ≤ n` and let the rows `x = 1, …, q` (`q ≥ 1`) carry number-preserving factors
`B_{x,y}(j_x)`, `C_{x,z}(k_x)`. Then the fermionic chain `X` of (79) satisfies
`‖X‖_η ≤ ‖τ‖^q η Π_{x=1}^q (Π_y max_{j_x} ‖B_{x,y}‖_{η−1} Π_z max_{k_x} ‖C_{x,z}‖_{η−1})` (Eq. (83)),
and every fermionic subchain of the form (80) (any link `β`/`χ` at any position `x′_0 ≤ q′`, outer
index `i`) satisfies
`‖B‖_η ≤ ‖τ‖^{q′} ‖ν‖_max η Π_{x′=1}^{q′} (Π_{y′} max_{j′_{x′}} ‖B′_{x′,y′}‖_{η−1} Π_{z′} max_{k′_{x′}} ‖C′_{x′,z′}‖_{η−1})`
(Eq. (84)). -/
theorem proposition_10 (n η : ℕ) (h1 : 1 ≤ η) (hη : η ≤ n) (τ ν : Matrix (Fin n) (Fin n) ℂ)
    (rows : List (List (Fin n → Op n) × List (Fin n → Op n))) (hrows : rows ≠ [])
    (hNP : ∀ r ∈ rows, ∀ f ∈ r.1 ++ r.2, ∀ i, IsNumberPreserving (f i)) :
    seminorm η (chainOp τ (fun _ _ _ => 1) rows) ≤
        opNorm τ ^ rows.length * (η : ℝ) *
          (rows.map fun r =>
            (r.1.map fun f => ⨆ i, seminorm (η - 1) (f i)).prod *
              (r.2.map fun f => ⨆ i, seminorm (η - 1) (f i)).prod).prod ∧
    ∀ (lk : Link) (x0 : ℕ), x0 < rows.length → ∀ i : Fin n,
      seminorm η (chainOp τ (linkW ν lk x0 i) rows) ≤
        opNorm τ ^ rows.length * maxNorm ν * (η : ℝ) *
          (rows.map fun r =>
            (r.1.map fun f => ⨆ i, seminorm (η - 1) (f i)).prod *
              (r.2.map fun f => ⨆ i, seminorm (η - 1) (f i)).prod).prod := by sorry

end FermiTrotter
