-- Prove2me | Theorems.hex_c9.hex_5f.Thm_GibbsBlockSep_corollary_A1
-- name    : GibbsBlockSep.corollary_A1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:56.88935+00:00
-- url     : https://prove2.me/theorems/c95fd758-b5ae-5833-b3e9-334f97e815de
-- title:
--   Corollary A1 — iterated bulk decomposition $g_\beta\propto(\prod_jM_j)\,\Omega\,(\prod_jM_j)^\dagger$ with the staircase middle operator $\Omega$
-- statement:
--   Let $H$ be a geometrically $r$-local ring Hamiltonian, $0<\gamma<1$, $0\le\beta<\infty$ and $1=k_0<k_1<\cdots<k_{n-1}<k_n=N+1\equiv1$ with $n\ge1$. Then there are operators $M_0,\dots,M_{n-1}$, QPIs $X_0,\dots,X_{n-1}$ and a constant $c>0$ with
--   $$g_\beta=c\,(M_0M_1\cdots M_{n-1})\,\Omega\,(M_0M_1\cdots M_{n-1})^\dagger,\qquad \Omega=\prod_{j=1}^ne^{-\beta H_{B_j}/2}(X_{n-1}\cdots X_0)(X_{n-1}\cdots X_0)^\dagger\prod_{j=1}^ne^{-\beta H_{B_j}/2},$$
--   where:
--   * $\operatorname{supp}M_j\subseteq[k_j-(m-1)/2,k_j+(m-1)/2]$ (modulo $N$), with $m$ as in Theorem A1 at $(\beta,\gamma)$;
--   * $X_0$ is a QPI with decay $\gamma$ anchored at $k_0=1$, with periodic windows;
--   * for $j\ge1$, $X_j$ is a QPI with decay $\gamma$ anchored at $k_j$ and supported on $[k_{j-1}+1,N]$;
--   * $H_{B_j}$ keeps the terms of $H$ whose window lies in $B_j=[k_{j-1}+1,k_j-1]$.
--
--   Differences from the source:
--   - reading: H = Σ_j h_j is a Hamiltonian with local terms h_j (Hermiticity of the individual terms is not stated) → every local term h_j is Hermitian (RingHam.hermitian); reason: the local terms of a Hamiltonian are physical interactions; the restrictions H_Λ, H\k, H_{Λ\b} that the paper exponentiates and orders in the Loewner sense are only Hamiltonians when the terms are Hermitian
--   - reading: H_{B_j}: "all terms whose support is not contained in B_j removed" → hamRegion: the terms whose window [j, j+r−1] lies in B_j; reason: the window is the paper's specification of the support of h_j (p. 2)
--   - reading: γ not quantified in the corollary → every γ ∈ (0, 1); reason: the corollary iterates Theorem A1, which holds for every 0 < γ < 1; App. A.3 fixes γ = 1/112 only afterwards
--   - reading: "m is defined as in Theorem A1" → m = mParam r β γ, Theorem A1's m at the corollary's β and γ; reason: literal reading; the iteration applies Theorem A1 at β/2, whose m is no larger, so the support condition is implied
--   - reading: g_β ∝ ∏_{j=0}^{n−1} M_j Ω ∏_{j=0}^{n−1} M_j^† → g_β = c (M_0⋯M_{n−1}) Ω (M_0⋯M_{n−1})† with c > 0; reason: the right factor is the adjoint of the left product, which is what conjugating Ω gives (g_β ∝ e^{−βH/2}(e^{−βH/2})†); the factors e^{−βH_{B_j}/2} commute (disjoint supports), so their order is immaterial
--   - reading: X_j "supported on [k_{j−1}+1, N] (k_{−1} = 0)" → X_0: IsQPI with cyclic windows anchored at 1; X_j, j ≥ 1: IsQPIChainIn γ k_j (k_{j−1}+1); reason: the same reading as in Lemma A1, which consumes these X_j
--   - encoding: sites 1, …, N of a ring, labels modulo N → Fin N with label z ↦ index (z − 1) mod N (siteOf); cyclic intervals cyc N a b; reason: Lean convention; the same sites and intervals
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Corollary A1, p. 7

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
import Definitions.hex_15.hex_19.Def_GibbsBlockSep_Hamiltonian
import Definitions.hex_a2.hex_a5.Def_GibbsBlockSep_QPI
import Definitions.hex_da.hex_0e.Def_GibbsBlockSep_Staircase

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- Corollary A1 (arXiv:2609.35973v1, p. 7). For `1 = k_0 < k_1 < ⋯ < k_n = N + 1 ≡ 1`, `0 < γ < 1` and
`0 ≤ β < ∞`: `g_β ∝ (∏_{j=0}^{n-1} M_j) Ω (∏_{j=0}^{n-1} M_j)†` with
`Ω = ∏_j e^{-βH_{B_j}/2} (X_{n-1}⋯X_0)(X_{n-1}⋯X_0)† ∏_j e^{-βH_{B_j}/2}`,
`supp(M_j) ⊆ [k_j - (m-1)/2, k_j + (m-1)/2]` (modulo `N`), `X_j` QPIs with decay `γ` anchored at `k_j`
supported on `[k_{j-1}+1, N]` (`X_0` cyclic), `B_j = [k_{j-1}+1, k_j - 1]` and `m` as in Theorem A1. -/
theorem corollary_A1 (N r n : ℕ) [NeZero N] (H : RingHam N r) (γ β : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hn : 0 < n) (k : ℕ → ℤ) (hk0 : k 0 = 1) (hmono : ∀ j < n, k j < k (j + 1)) (hkn : k n = (N : ℤ) + 1) :
    ∃ (M X : Fin n → Op N) (c : ℝ), 0 < c ∧
      (∀ j : Fin n, IsSupportedOn (M j) (cyc N (k j.val - ((mParam r β γ : ℤ) - 1) / 2)
        (k j.val + ((mParam r β γ : ℤ) - 1) / 2) : Set (Fin N))) ∧
      IsQPI γ 1 (X ⟨0, hn⟩) ∧
      (∀ j : Fin n, 1 ≤ j.val → IsQPIChainIn γ (k j.val) (k (j.val - 1) + 1) (X j)) ∧
      H.gibbs β = ((c : ℝ) : ℂ) • ((List.ofFn M).prod * middleOp H β n k X * ((List.ofFn M).prod)ᴴ) := by sorry

end GibbsBlockSep
