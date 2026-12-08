-- Prove2me | Theorems.hex_4f.hex_a3.Thm_GibbsBlockSep_claim_proposition_A1
-- name    : GibbsBlockSep.claim_proposition_A1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:56.89224+00:00
-- url     : https://prove2.me/theorems/4fa338be-8d04-5897-8dcc-c63349d5a351
-- title:
--   Claim (proof of Proposition A1) — $R+\bigotimes_{j\in S}\Delta_j$ is positive and separable across the midpoint of block $j_0$
-- statement:
--   Use the App. A.3 parameters:
--   * $\gamma=1/112$, and $m$ the least odd integer $\ge\exp[r\tilde\beta(20\cdot112)^{2r}]$;
--   * $L=\lceil e^{9m}\rceil$;
--   * $k_j=1+jm$, block $j=[k_{j-1}+1,k_j]$ of $m$ sites, $B_j=[k_{j-1}+1,k_j-1]$ and $\bar k_j=\lfloor(k_{j-1}+k_j)/2\rfloor$.
--
--   Let $H$ be a geometrically $r$-local ring Hamiltonian and $\beta\ge0$. Let $S=\{s_0+1,\dots,s_0+L\}$ be a superblock lying in the ring, i.e. $(s_0+L)m\le N$. For $j\in S$, let $\omega_j$ be unit-trace product density matrices on block $j$ with $\omega_j\succeq64^{-m}\mathbb 1$. Define
--   $$G_j=e^{-\frac\beta2H_{B_j}}\omega_je^{-\frac\beta2H_{B_j}},\qquad G'_j=64^{-m}\tilde C_\beta^{-1}e^{-\beta H_{[k_{j-1}+1,\bar k_j-1]}}\otimes e^{-\beta H_{[\bar k_j+1,k_j-1]}},\qquad\Delta_j=G_j-G'_j.$$
--   Here $G'_j$ is the identity on the sites $\bar k_j$ and $k_j$. Fix $j_0\in S$ and let $R=G'_{j_0}\otimes\bigotimes_{j\in S,j\ne j_0}G_j$.
--
--   Then the operator $R+\bigotimes_{j\in S}\Delta_j$ is positive semidefinite and separable across the midpoint of block $j_0$. That is, it is a finite sum $\sum_iL_i\otimes R_i$ of positive semidefinite operators, with $L_i$ on the sites $[k_{s_0}+1,\bar k_{j_0}]$ and $R_i$ on $[\bar k_{j_0}+1,k_{s_0+L}]$.
--
--   Differences from the source:
--   - reading: H = Σ_j h_j is a Hamiltonian with local terms h_j (Hermiticity of the individual terms is not stated) → every local term h_j is Hermitian (RingHam.hermitian); reason: the local terms of a Hamiltonian are physical interactions; the restrictions H_Λ, H\k, H_{Λ\b} that the paper exponentiates and orders in the Loewner sense are only Hamiltonians when the terms are Hermitian
--   - reading: the context of the proof of Proposition A1 (fixed label ν, ω_j from Lemma A1, Eqs. (A6)–(A8)) → every object is a hypothesis or a definition: m = mA3 r β, L = Lsb m, k_j = 1 + jm, S = {s₀+1, …, s₀+L} inside the ring, product states ω_j = ⊗ τ_i with ω_j ⪰ 64^{−m}1, G_j, G′_j, Δ_j, R as defined; reason: the claim is stated inside a proof; its context has to be explicit
--   - reading: L = exp(9m) → L = ⌈exp(9m)⌉; reason: the number of blocks must be an integer, and the proof's bound (1 − e^{−7m})^L ≤ exp(−e^{2m}) needs L ≥ e^{9m}
--   - generalization: S a superblock S_s = {(s−1)L+1, …, sL} → any L consecutive block labels S = {s₀+1, …, s₀+L} with (s₀+L)m ≤ N; reason: the claim and its proof use only that S consists of L consecutive blocks of m sites; s₀ = (s−1)L gives the paper's superblock S_s
--   - reading: G′_j = 64^{−m} C̃_β^{−1} e^{−βH_{[k_{j−1}+1, k̄_j−1]}} ⊗ e^{−βH_{[k̄_j+1, k_j−1]}} → the same operator, the identity on the sites k̄_j and k_j; reason: the two factors act on [k_{j−1}+1, k̄_j − 1] and [k̄_j + 1, k_j − 1] only
--   - reading: "separable across the midpoint of the block at j0" → IsSepAcross with Sl = [k_{s₀}+1, k̄_{j₀}] and Sr = [k̄_{j₀}+1, k_{s₀+L}]: a finite sum of products of PSD operators supported on the two sides; reason: separability across a cut of the superblock (the operator is the identity off the superblock)
--   - encoding: tensor products ⊗_{j ∈ S} over blocks → ordered products (lprod) of operators on the whole ring that are the identity off their blocks; reason: operators on disjoint sites commute and their product is their tensor product
--   - encoding: sites 1, …, N of a ring, labels modulo N → Fin N with label z ↦ index (z − 1) mod N (siteOf); cyclic intervals cyc N a b; reason: Lean convention; the same sites and intervals
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Claim (proof of Proposition A1), p. 8

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
import Definitions.hex_15.hex_19.Def_GibbsBlockSep_Hamiltonian
import Definitions.hex_da.hex_0e.Def_GibbsBlockSep_Staircase

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- Claim in the proof of Proposition A1 (arXiv:2609.35973v1, p. 8). With the App. A.3 parameters
(`γ = 1/112`, `m`, `L = ⌈e^{9m}⌉`, `k_j = 1 + jm`), a superblock `S = {s₀+1, …, s₀+L}` of blocks of `m`
sites, unit-trace product density matrices `ω_j ⪰ 64^{-m} 1` on the blocks `j ∈ S`, `G_j`, `G'_j`,
`Δ_j = G_j - G'_j` as in Eq. (A6), `j₀ ∈ S` and `R = G'_{j₀} ⊗ ⨂_{j ≠ j₀} G_j`: the operator
`R + ⨂_{j ∈ S} Δ_j` is positive and separable across the midpoint of block `j₀`. -/
theorem claim_proposition_A1 (N r : ℕ) [NeZero N] (H : RingHam N r) (β : ℝ) (hβ : 0 ≤ β) (m L : ℕ) (hm : m = mA3 r β) (hL : L = Lsb m) (s₀ : ℕ) (hS : (s₀ + L) * m ≤ N) (τ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hτ : ∀ j ∈ Finset.Icc (s₀ + 1) (s₀ + L), ∀ i ∈ blockSet N (kEven m) j, IsQubitState (τ i)) (hω : ∀ j ∈ Finset.Icc (s₀ + 1) (s₀ + L), LoewnerLE ((((64 : ℝ) ^ (-(m : ℤ)) : ℝ) : ℂ) • (1 : Op N)) (siteProd (embedOn (blockSet N (kEven m) j) τ))) (j₀ : ℕ) (hj₀ : j₀ ∈ Finset.Icc (s₀ + 1) (s₀ + L)) :
    (Rop H β m (kEven m) τ s₀ L j₀ + lprod (DeltaOp H β m (kEven m) τ) (s₀ + 1) L).PosSemidef ∧
      IsSepAcross (Rop H β m (kEven m) τ s₀ L j₀ + lprod (DeltaOp H β m (kEven m) τ) (s₀ + 1) L)
        (cyc N (kEven m s₀ + 1) (kbar (kEven m) j₀)) (cyc N (kbar (kEven m) j₀ + 1) (kEven m (s₀ + L))) := by sorry

end GibbsBlockSep
