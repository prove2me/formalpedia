-- Prove2me | Theorems.hex_8c.hex_a6.Thm_GibbsBlockSep_proposition_A1
-- name    : GibbsBlockSep.proposition_A1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:19.305074+00:00
-- url     : https://prove2.me/theorems/8ca6eb3f-a1b3-56ec-8068-19908ad46daa
-- title:
--   Proposition A1 — the middle operator $\Omega$ is a sum of PSD operators with a product cut at the midpoint of a block in every superblock
-- statement:
--   Use the App. A.3 parameters:
--   * $\gamma=1/112$, $m$ (Theorem A1's $m$ at $\gamma=1/112$) and $L=\lceil e^{9m}\rceil$;
--   * $n=\lfloor N/m\rfloor$ blocks $[k_{j-1}+1,k_j]$ with $k_j=1+jm$ for $j<n$ and $k_n=N+1$, so the leftover sites join block $n$;
--   * $q=\lfloor n/L\rfloor$ superblocks $S_s=\{(s-1)L+1,\dots,sL\}$, with the leftover blocks joining $S_q$;
--   * $N\ge mL$, so that $q\ge1$.
--
--   Let $H$ be a geometrically $r$-local ring Hamiltonian and $\beta\ge0$. Let $X_0,\dots,X_{n-1}$ be QPIs as in Corollary A1 with decay $1/112$: $X_0$ anchored at 1 with periodic windows, and $X_j$ anchored at $k_j$ and supported on $[k_{j-1}+1,N]$. Let $\Omega$ be the middle operator of Corollary A1.
--
--   Then $\Omega=\sum_\mu\Omega^{(\mu)}$, a finite sum of positive semidefinite operators. For every $\mu$ and every superblock $S_s$ there is $j_*(s,\mu)\in S_s$ such that
--   $$\Omega^{(\mu)}=\bigotimes_{s=1}^q\Omega^{(\mu)}_{A^{(\mu)}_s},\qquad A^{(\mu)}_s=[\bar k_{j_*(s,\mu)}+1,\bar k_{j_*(s+1,\mu)}]\quad(s+1\text{ read cyclically}),$$
--   where each factor $\Omega^{(\mu)}_{A^{(\mu)}_s}\succeq0$ is supported on $A^{(\mu)}_s$. Each factor is itself the product of positive semidefinite operators on the elementary pieces of $A^{(\mu)}_s$:
--   * the right half $[\bar k_{j_*}+1,k_{j_*}]$ of block $j_*(s,\mu)$;
--   * the whole blocks strictly between $j_*(s,\mu)$ and $j_*(s+1,\mu)$;
--   * the left half $[k_{j_*-1}+1,\bar k_{j_*}]$ of block $j_*(s+1,\mu)$.
--
--   Differences from the source:
--   - reading: H = Σ_j h_j is a Hamiltonian with local terms h_j (Hermiticity of the individual terms is not stated) → every local term h_j is Hermitian (RingHam.hermitian); reason: the local terms of a Hamiltonian are physical interactions; the restrictions H_Λ, H\k, H_{Λ\b} that the paper exponentiates and orders in the Loewner sense are only Hamiltonians when the terms are Hermitian
--   - reading: "we have ignored rounding issues: … the remaining sites can be absorbed into an adjacent block/superblock"; n = N/m, 1 ≤ s ≤ n/L → n = ⌊N/m⌋ with k_n = N + 1 (leftover sites in block n), q = ⌊n/L⌋ with the leftover blocks in superblock q, L = ⌈e^{9m}⌉, and the hypothesis mL ≤ N (q ≥ 1); reason: the rounding the paper describes (and App. B uses for the superblocks); the statement's superblocks exist only when N ≥ mL
--   - reading: "The operator Ω of Corollary A1" → Ω built from any QPIs X_0, …, X_{n−1} meeting Corollary A1's conditions with γ = 1/112; reason: the proof uses only those properties of the X_j (through Lemma A1); the universal reading covers the operator produced by Corollary A1
--   - generalization: each factor Ω_{A_s} ⪰ 0 "is itself a product operator over each of the elementary blocks" → each factor is a product of PSD operators supported on the elementary pieces (half blocks at the cuts, whole blocks in between), and is itself PSD and supported on A_s; reason: a product of PSD pieces is a PSD product operator, so this specializes to the source; the proof's pieces are PSD (halves of G′_j, G_j, Δ_j and the stabilizer-sandwiched halves)
--   - encoding: ⊗_{s=1}^{n/L}; A_q = [k̄_{j*(q)}+1, k̄_{j*(q+1)}] with q + 1 → 1 → ordered product lprod of commuting factors with disjoint supports; A_q = cyc N (k̄_{j*(q)}+1) (k̄_{j*(1)} + N); reason: Lean convention; the same operators and regions
--   - encoding: sites 1, …, N of a ring, labels modulo N → Fin N with label z ↦ index (z − 1) mod N (siteOf); cyclic intervals cyc N a b; reason: Lean convention; the same sites and intervals
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Proposition A1, p. 7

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

/-- Proposition A1 (arXiv:2609.35973v1, p. 7). With the App. A.3 parameters (`γ = 1/112`, `m`,
`L = ⌈e^{9m}⌉`, `n = ⌊N/m⌋` blocks `[k_{j-1}+1, k_j]`, `k_j = 1 + jm` for `j < n`, `k_n = N + 1`,
`q = ⌊n/L⌋ ≥ 1` superblocks `S_s = {(s-1)L+1, …, sL}`, the last one also holding the leftover blocks),
the operator `Ω` of Corollary A1 built from any QPIs `X_0, …, X_{n-1}` as in Corollary A1 (decay `1/112`)
is a sum `Ω = ∑_μ Ω^{(μ)}` of positive semidefinite operators such that for each superblock `S_s` there is
`j_*(s, μ) ∈ S_s` with `Ω^{(μ)} = ⨂_{s=1}^q Ω^{(μ)}_{A_s}`, `A_s = [k̄_{j_*(s,μ)} + 1, k̄_{j_*(s+1,μ)}]`,
every factor positive semidefinite and itself a product over the elementary blocks it meets (the right
half of block `j_*(s, μ)`, the blocks in between, the left half of block `j_*(s+1, μ)`). -/
theorem proposition_A1 (N r : ℕ) [NeZero N] (H : RingHam N r) (β : ℝ) (hβ : 0 ≤ β) (m L : ℕ) (hm : m = mA3 r β) (hL : L = Lsb m) (hN : m * L ≤ N) (X : ℕ → Op N) (hX0 : IsQPI (1 / 112) 1 (X 0)) (hX : ∀ j, 1 ≤ j → j < N / m → IsQPIChainIn (1 / 112) (kA3 N m j) (kA3 N m (j - 1) + 1) (X j)) :
    let n := N / m
    let q := n / L
    let k := kA3 N m
    let inSB : ℕ → ℕ → Prop := fun s j => (s - 1) * L + 1 ≤ j ∧ j ≤ (if s = q then n else s * L)
    let nx : ℕ → ℕ := fun s => if s = q then 1 else s + 1
    ∃ (K : ℕ) (Ωμ : Fin K → Op N) (js : Fin K → ℕ → ℕ) (Ωs : Fin K → ℕ → Op N)
      (Pl Pr Pw : Fin K → ℕ → Op N),
      middleOp H β n k (fun j : Fin n => X j.val) = ∑ μ, Ωμ μ ∧
      ∀ μ, (Ωμ μ).PosSemidef ∧
        (∀ s ∈ Finset.Icc 1 q, inSB s (js μ s)) ∧
        Ωμ μ = lprod (Ωs μ) 1 q ∧
        (∀ j ∈ Finset.Icc 1 n, (Pw μ j).PosSemidef ∧ IsSupportedOn (Pw μ j) (blockSet N k j : Set (Fin N))) ∧
        ∀ s ∈ Finset.Icc 1 q,
          (Ωs μ s).PosSemidef ∧
          IsSupportedOn (Ωs μ s) (cyc N (kbar k (js μ s) + 1)
            (kbar k (js μ (nx s)) + (if s = q then (N : ℤ) else 0)) : Set (Fin N)) ∧
          (Pr μ (js μ s)).PosSemidef ∧ IsSupportedOn (Pr μ (js μ s)) (rightHalf N k (js μ s) : Set (Fin N)) ∧
          (Pl μ (js μ s)).PosSemidef ∧ IsSupportedOn (Pl μ (js μ s)) (leftHalf N k (js μ s) : Set (Fin N)) ∧
          Ωs μ s = Pr μ (js μ s) *
            lprod (fun j => Pw μ ((j - 1) % n + 1)) (js μ s + 1)
              (js μ (nx s) + (if s = q then n else 0) - js μ s - 1) *
            Pl μ (js μ (nx s)) := by sorry

end GibbsBlockSep
