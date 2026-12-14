-- Prove2me | Theorems.hex_8d.hex_69.Thm_FasterRandDD_corollary_1
-- name    : FasterRandDD.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:20.878375+00:00
-- url     : https://prove2.me/theorems/8d69c0cc-3f42-549d-854d-29b759e9ae85
-- title:
--   Corollary 1 — randomized UDD_K has subsystem error O(T^{2K+2})
-- statement:
--   Let the system be one qubit and the bath finite-dimensional, $B_I,B_Z$ Hermitian, $H=I\otimes B_I+Z\otimes B_Z$, $K\ge1$, $D(T)$ the $K$-th order UDD propagator ($X$ pulses at $t_j=T\sin^2(j\pi/(2K+2))$, $j=1,\dots,K$ for even $K$, $j=1,\dots,K+1$ for odd $K$) and
--   $$\rho_S^{\rm ran}(T)=\operatorname{tr}_B\Big(\tfrac12D\rho D^\dagger+\tfrac12(XDX)\rho(XDX)^\dagger\Big),\qquad\rho=\rho_S\otimes\rho_B .$$
--   Then $\tfrac12\|\rho_S^{\rm ran}(T)-\rho_S\|_1=O(T^{2K+2})$ uniformly in the states: there are $C\ge0$ and $T_0>0$ (depending on $K,B_I,B_Z$) such that $\tfrac12\|\rho_S^{\rm ran}(T)-\rho_S\|_1\le C\,T^{2K+2}$ for all $T\in(0,T_0]$ and all density matrices $\rho_S,\rho_B$.
--
--   Differences from the source:
--   - encoding: ½‖ρ_S^ran(T) − ρ_S(0)‖₁ = O(T^{2K+2}), ∀ ρ_S(0) → ∃ C ≥ 0, ∃ T₀ > 0, ∀ T ∈ (0,T₀], ∀ ρ_S, ρ_B: ½‖ρ_S^ran(T) − ρ_S‖₁ ≤ C T^{2K+2}; reason: the asymptotics are T → 0⁺ with K, B_I, B_Z fixed (UDD suppresses error as T shrinks); the constant is uniform in the states, as the bound of Theorem S6 it comes from
--   - reading: the UDD_K sequence of [12]: K (or K+1) X pulses at t_j = Tδ_j (S149) → D = e^{−iH(T−t_N)}(X⊗I)e^{−iH(t_N−t_{N−1})}⋯(X⊗I)e^{−iH(t_1)} with N = K (even K) or K+1 (odd K), the last pulse of odd K at t_{K+1} = T; reason: (S149) with t₀ = 0; the pulse at T makes the number of X pulses even so D = I⊗E_I + Z⊗E_Z (S150)
--   - reading: '∀ ρ_S(0)' with an unspecified bath state → all density matrices ρ_S and ρ_B; reason: the setting ρ = ρ_S⊗ρ_B of (S133)
--   - reading: an arbitrary bath (dimension not stated) and channels in the diamond/trace norm framework of Watrous [46] → finite-dimensional system and bath of arbitrary dimensions (finite index types); reason: the paper's channel framework (diamond and trace norms, partial trace) is finite-dimensional; planning decision recorded in BRIEF standing assumptions
--   - encoding: H = I⊗B_I + Z⊗B_Z a Hamiltonian → B_I, B_Z Hermitian; reason: H is Hermitian exactly when B_I and B_Z are
-- source:
--   C. Yi, L. Kim, M. Marvian, Faster Randomized Dynamical Decoupling, arXiv:2409.18369v2, Corollary 1, p. 4 (PDF p. 4)

import Mathlib
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_42.hex_c8.Def_FasterRandDD_Pauli
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD
import Definitions.hex_4e.hex_43.Def_FasterRandDD_Protocols

open Matrix
open scoped Kronecker

/-!
Corollary 1 (randomized UDD) — Yi, Kim, Marvian, *Faster Randomized Dynamical Decoupling*,
arXiv:2409.18369v2, main text p. 4, Eqs. (15)–(16) (PDF p. 4); SM pp. 16–17, Eqs. (S148)–(S154).

One system qubit, a finite bath with basis `b`, Hermitian `B_I`, `B_Z`, `H = I ⊗ B_I + Z ⊗ B_Z`,
`K ≥ 1`, `D(T)` the K-th order UDD propagator (X pulses at `t_j = T sin²(jπ/(2K+2))`,
`j = 1, …, K` for even `K`, `j = 1, …, K+1` for odd `K`) and
`ρ_S^ran(T) = tr_B(½ D ρ D† + ½ (XDX) ρ (XDX)†)`, `ρ = ρ_S ⊗ ρ_B`.
`½‖ρ_S^ran(T) - ρ_S(0)‖₁ = O(T^{2K+2})` (`T → 0⁺`, uniformly in the states) is stated as: there are
`C ≥ 0` and `T₀ > 0` (depending on `K`, `B_I`, `B_Z`) with the bound `C T^{2K+2}` for every
`T ∈ (0, T₀]` and all densities `ρ_S`, `ρ_B`.
-/

namespace FasterRandDD

theorem corollary_1 {b : Type} [Fintype b] [DecidableEq b]
    (BI BZ : Matrix b b ℂ) (hBI : BI.IsHermitian) (hBZ : BZ.IsHermitian)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T0 : ℝ, 0 < T0 ∧
      ∀ T : ℝ, 0 < T → T ≤ T0 →
        ∀ (ρS : Matrix (Fin 2) (Fin 2) ℂ) (ρB : Matrix b b ℂ), IsDensity ρS → IsDensity ρB →
          QAlgorithms.traceNorm (randomizedUDDState K BI BZ T ρS ρB - ρS) / 2 ≤
            C * T ^ (2 * K + 2) := by sorry
