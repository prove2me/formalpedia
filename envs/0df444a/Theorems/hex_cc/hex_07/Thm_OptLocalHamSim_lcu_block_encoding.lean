-- Prove2me | Theorems.hex_cc.hex_07.Thm_OptLocalHamSim_lcu_block_encoding
-- name    : OptLocalHamSim.lcu_block_encoding
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:19:02.430306+00:00
-- url     : https://prove2.me/theorems/cc0704d4-5243-5dbe-999b-5a5b70bde574
-- title:
--   Section 4, eq. (84) — a nearest-neighbor circuit of depth $O(M)$ block-encoding the finite LCU operator $\hat A_Q/2$
-- statement:
--   The circuit construction of Section 4 of the paper (pp. 23–31), as one statement: the block encoding of eq. (84), p. 31,
--
--   $$\iota_0^\dagger\,\mathsf B\,\iota_0=\sum_z\pi(z)\Big(\prod_u\zeta_u(z)\Big)W_z=\hat A_Q/2,$$
--
--   is realised by a nearest-neighbor circuit $\mathsf B$ with depth $O(M)$, $O(vM)$ gates and a fixed number of ancillary qubits per site, which preserves the zero-work subspace (p. 33, after Lemma 15).
--
--   **Setting.** A rectangular $D$-dimensional block with $v=\prod_jL_j$ sites, side lengths $L_j\in[c_-M,c_+M]$, and $q$ data qubits per site. A Hamiltonian $H=\sum_Zh_Z$ with range $R$ and local strength at most $1$ (Eq. (1)). A coloring of its Pauli summands into $c$ classes with disjoint supports within a class (Eq. (18)), and the Suzuki formula $C(s)$ of even order $p\ge2$ over the color classes (Eq. (21)). A table of $2^a$ entries $(c_\lambda,\omega_\lambda,P_\lambda)$ with $2^a\le C_{\rm tab}v$, each assigned to a site $x_\lambda$, at most $B$ entries per site, $P_\lambda$ a Pauli string whose non-identity factors lie within distance $\rho$ of $x_\lambda$. A step $s\in(0,1]$, constants $c_*,\omega_*\ge1$, a number $r\ge1$ of microsteps and a degree threshold $Q\ge p+1$ with $r\log M\le C_{\rm par}M$ and $Q\log M\le C_{\rm par}M$. The operator $\hat A_Q$ is the one of eq. (53) for these data, with $h=s$ and $C=C(s)$, and its coefficient factors are assumed to be contractions: $|\chi_\lambda|\le1$ and $|z_{\lambda,\beta}|\le1$ for $\beta<m$ (eqs. (51), (58), (67)).
--
--   **Claim.** There are $M_0$, $C>0$ and numbers $K_s$, $K_w$ of signal and work ancillas per site, depending only on $D,q,R,p,c,B,\rho,C_{\rm tab},c_-,c_+,C_{\rm par}$, such that for every $M\ge M_0$ and all data as above there is a nearest-neighbor circuit $\mathsf B$ on $K_s+K_w$ ancillas per site with
--
--   - depth at most $CM$ and at most $CvM$ gates;
--   - $\mathsf B$ maps every basis state with all work ancillas zero to a superposition of basis states with all work ancillas zero;
--   - $\iota_0^\dagger\,\mathsf B\,\iota_0=\tfrac12\hat A_Q$, where $\iota_0$ initialises all signal and work ancillas to zero.
--
--   **Formalization Note**
--   - Circuits are those of the mission: arbitrary one-qubit unitaries and CNOTs between wires at the same or adjacent sites (`IsNN`). The first $K_s$ ancillas of each site form the signal register, the other $K_w$ the work register.
--   - The paper obtains its parameters $r,Q=\Theta(M/\log M)$ in §5.2; here they are free subject to the two upper bounds, which give the paper's $N=r+\lfloor Q/(p+1)\rfloor$ records of width $O(\log M)$ with total length $O(M)$.
--   - The table is not required to be the one of Lemma 7: only its size (a power of two, as after the paper's padding), its locality and the contraction bounds are used. The paper numbers the entries so that the address splits into subblock and local entry (eq. (77)); here the assignment $\lambda\mapsto x_\lambda$ is arbitrary. Renumbering the entries does not change $\hat A_Q$, since the address is uniformly distributed.
--   - The statement asks only for the block encoding and the invariance of the zero-work subspace, not for the form of SELECT in eq. (14). The amplitude amplification of §5.1, including its signal reflection, is not part of it.
--   - It covers $D=1$ (the paper's Appendix B) as well as $D\ge2$.
-- source:
--   Shen, Wu, Yao, Yuan, Zhang, Toward an Optimal Quantum Algorithm for Geometrically Local Hamiltonian Simulation, STOC 2027 submission (held version, sha256 44a9768a…), Section 4 (nearest-neighbor implementation of the LCU), eq. (84), pp.23–32

import Definitions.hex_d0.hex_3a.Def_ConstDepthUnitary_Gate
import Definitions.hex_4a.hex_07.Def_ConstDepthUnitary_Circuit
import Definitions.hex_58.hex_1e.Def_OptLocalHamSim_Site
import Definitions.hex_01.hex_dc.Def_OptLocalHamSim_IsLocalHam
import Definitions.hex_6c.hex_35.Def_OptLocalHamSim_Summand
import Definitions.hex_41.hex_ce.Def_OptLocalHamSim_suzuki
import Definitions.hex_ad.hex_bb.Def_OptLocalHamSim_LCUData
import Definitions.hex_84.hex_3a.Def_OptLocalHamSim_IsNN
import Definitions.hex_6f.hex_0b.Def_OptLocalHamSim_oaaCircuit

open scoped Matrix

namespace OptLocalHamSim

theorem lcu_block_encoding (D q : ℕ) (hD : 1 ≤ D) (hq : 1 ≤ q) (R : ℝ) (p : ℕ) (hp : Even p)
    (hp2 : 2 ≤ p) (c B ρ : ℕ) (Ctab cm cp Cpar : ℝ) (hcm : 0 < cm) (hcmp : cm ≤ cp) :
    ∃ M₀ C : ℝ, 0 < C ∧ ∃ Ks Kw : ℕ,
      ∀ M : ℝ, M₀ ≤ M → ∀ (L : Fin D → ℕ), (∀ j, cm * M ≤ (L j : ℝ) ∧ (L j : ℝ) ≤ cp * M) →
      ∀ h : Finset (Site L) → Matrix (Dat L q → Bool) (Dat L q → Bool) ℂ, IsLocalHam R 1 h →
      ∀ col : Summand h → Fin c, IsProperColoring col →
      ∀ a : ℕ, ((2 ^ a : ℕ) : ℝ) ≤ Ctab * ((∏ j, L j : ℕ) : ℝ) →
      ∀ (x : Fin (2 ^ a) → Site L) (σ : Fin (2 ^ a) → Dat L q → Fin 4)
        (cc : Fin (2 ^ a) → ℂ) (ω : Fin (2 ^ a) → ℝ),
        (∀ y : Site L, (Finset.univ.filter fun l => x l = y).card ≤ B) →
        (∀ l (dq : Dat L q), σ l dq ≠ 0 → l1dist (x l) dq.1 ≤ ρ) →
      ∀ (s cs ωs : ℝ), 0 < s → s ≤ 1 → 1 ≤ cs → 1 ≤ ωs →
      ∀ r Q : ℕ, 1 ≤ r → p + 1 ≤ Q → (r : ℝ) * Real.log M ≤ Cpar * M →
        (Q : ℝ) * Real.log M ≤ Cpar * M →
      ∀ d : LCUData (Dat L q → Bool),
        d = ⟨2 ^ a, cc, ω, fun l => pauliString (σ l), suzuki (colorHam col) p s, p, r, Q, s, cs, ωs⟩ →
        (∀ l, ‖d.χ l‖ ≤ 1) → (∀ l, ∀ β < d.m, ‖d.zfac l β‖ ≤ 1) →
        ∃ U : ConstDepthUnitary.Circuit (Wire L q (Ks + Kw)), IsNN U ∧
          (U.depth : ℝ) ≤ C * M ∧
          (U.size : ℝ) ≤ C * ((∏ j, L j : ℕ) : ℝ) * M ∧
          (∀ u v : Wire L q (Ks + Kw) → Bool,
            (∀ (site : Site L) (k : Fin Kw), v (Sum.inr (site, Fin.natAdd Ks k)) = false) →
            (∃ (site : Site L) (k : Fin Kw), u (Sum.inr (site, Fin.natAdd Ks k)) = true) →
            U.matrix u v = 0) ∧
          (iota0 (L := L) (q := q) (K := Ks + Kw))ᴴ * U.matrix *
              iota0 (L := L) (q := q) (K := Ks + Kw) = (1 / 2 : ℂ) • d.AhatQ := by sorry

end OptLocalHamSim
