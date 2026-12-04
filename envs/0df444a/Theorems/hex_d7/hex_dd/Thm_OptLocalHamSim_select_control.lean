-- Prove2me | Theorems.hex_d7.hex_dd.Thm_OptLocalHamSim_select_control
-- name    : OptLocalHamSim.select_control
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T16:11:25.220773+00:00
-- url     : https://prove2.me/theorems/d7ddb082-4ea2-55b6-86d6-bd739e361576
-- title:
--   Section 4, classical control of SELECT — nearest-neighbor reversible circuits that load the pipelined control flags and apply the label phases in depth $O(M)$
-- statement:
--   The classical-control part of the nearest-neighbor implementation of the LCU (Section 4 of the paper, pp. 23–31), stated for a pipelined schedule. The paper's construction distributes the slot records through the block in order and lets each local subblock act on the data when a record arrives; this statement isolates the reversible bit manipulation and the diagonal coefficient phases, with no operation on the data qubits.
--
--   **Setting.** A rectangular $D$-dimensional block with side lengths $L_j\in[c_-M,c_+M]$ and $q$ data qubits per site. LCU data (eqs. (40)–(53)) with $A=2^a\le C_{\rm tab}v$ table entries, $v=\prod_jL_j$, with $r\ge1$, $Q\ge p+1$, $r\log M, Q\log M\le C_{\rm par}M$ and contraction factors $|\chi_\lambda|\le1$, $|z_{\lambda,\beta}|\le1$. Every entry $\lambda$ is assigned a site $x_\lambda$, at most $B$ per site. A natural number $m$ (the number of control stages of one formula step, unrelated to the offset width of eq. (40)) and a lower bound $w_{\min}$ on the segment width are given.
--
--   **Claim.** For $M$ large, there are: a numbering of the $A$ entries by $a$ address bits; positions among the signal ancillas for the label bits and phase qubits of the $N$ slots; a segment width $w_0>w_{\min}$ along the first axis; flag and control ancillas among the work ancillas; and nearest-neighbor circuits $\mathrm{Ph}$, $\mathrm{Ld}_t$, $\mathrm{Fin}$ of total depth $O(M)$ and total size $O(vM)$, with a constant number of ancillas per site, such that for every value of the signal ancillas, with the work ancillas zero:
--
--   - $\mathrm{Ph}$ is diagonal and multiplies by the product, over active insertion slots, of the diagonal entries of the phase-average gates $D_{\rm ph}$ (eq. (12)) of the coefficient factors $f(J)$, $\gamma(\tilde b)$, $\chi_\lambda$ and $z_{\lambda,\beta}$ at the slot's phase qubits;
--   - $\mathrm{Ld}_t$, $t<T=2N(m+1)+L_1$, permutes ancilla basis states through states $S_0,\dots,S_T$, and $\mathrm{Fin}$ returns $S_T$ to $S_0$, leaving the data untouched;
--   - after step $t$, the flag of entry $\lambda$ (at site $x_\lambda$) is on exactly when $t=2v(m+1)+\lfloor (x_\lambda)_1/w_0\rfloor$ for an active insertion slot $v$ with address $\lambda$; the $k$-th formula control at a site $s$ is on exactly when $t=2(v(m+1)+k+1)+\lfloor s_1/w_0\rfloor$ for an active formula slot $v$; and a scratch qubit is zero.
--
--   **Formalization Note**
--   - The paper does not state this as a separate result; it is the control part of its construction (Sections 4.1–4.5), reorganised as a pipeline so that the data-side operations are separate. The entry numbering is free (eq. (77) fixes one such numbering in the paper); the assignment $x$ is arbitrary.
--   - `d` is the LCU data of the mission; its matrices $P_\lambda$ and $C$ play no role.
--   - Circuits are those of the mission: one-qubit unitaries and CNOTs between wires at the same or adjacent sites. The head layer acts first.
-- source:
--   Shen, Wu, Yao, Yuan, Zhang, Toward an Optimal Quantum Algorithm for Geometrically Local Hamiltonian Simulation, STOC 2027 submission (held version, sha256 44a9768a…), Section 4, classical control of the nearest-neighbor SELECT (pipelined formulation), pp.23–31

import Definitions.hex_d0.hex_3a.Def_ConstDepthUnitary_Gate
import Definitions.hex_4a.hex_07.Def_ConstDepthUnitary_Circuit
import Definitions.hex_58.hex_1e.Def_OptLocalHamSim_Site
import Definitions.hex_85.hex_3d.Def_OptLocalHamSim_Dph
import Definitions.hex_ad.hex_bb.Def_OptLocalHamSim_LCUData
import Definitions.hex_84.hex_3a.Def_OptLocalHamSim_IsNN

open scoped Matrix

namespace OptLocalHamSim

open ConstDepthUnitary

theorem select_control (D q : ℕ) (hD : 1 ≤ D) (hq : 1 ≤ q) (B m wmin : ℕ) (Ctab cm cp Cpar : ℝ)
    (hcm : 0 < cm) (hcmp : cm ≤ cp) :
    ∃ M₀ C : ℝ, 0 < C ∧ ∃ Ks Kw : ℕ,
      ∀ M : ℝ, M₀ ≤ M → ∀ (L : Fin D → ℕ), (∀ j, cm * M ≤ (L j : ℝ) ∧ (L j : ℝ) ≤ cp * M) →
      ∀ a : ℕ, ((2 ^ a : ℕ) : ℝ) ≤ Ctab * ((∏ j, L j : ℕ) : ℝ) →
      ∀ d : LCUData (Dat L q → Bool), d.A = 2 ^ a → 1 ≤ d.r → d.p + 1 ≤ d.Q →
        (d.r : ℝ) * Real.log M ≤ Cpar * M → (d.Q : ℝ) * Real.log M ≤ Cpar * M →
        (∀ l, ‖d.χ l‖ ≤ 1) → (∀ l, ∀ β < d.m, ‖d.zfac l β‖ ≤ 1) →
      ∀ x : Fin d.A → Site L, (∀ y : Site L, (Finset.univ.filter fun l => x l = y).card ≤ B) →
      ∃ (e : (Fin a → Bool) ≃ Fin d.A)
        (pos : Fin d.N × (Unit ⊕ Fin a ⊕ Fin d.m ⊕ Fin (d.m + 3)) → Site L × Fin Ks)
        (w₀ : ℕ) (flg : Fin d.A → Fin Kw) (fctl : Fin m → Fin Kw) (scr : Fin Kw)
        (Ph Fin' : Circuit (Wire L q (Ks + Kw))) (Ld : ℕ → Circuit (Wire L q (Ks + Kw))),
        Function.Injective pos ∧ wmin < w₀ ∧
        (∀ l l', x l = x l' → flg l = flg l' → l = l') ∧ (∀ k, fctl k ≠ scr) ∧
        IsNN Ph ∧ IsNN Fin' ∧ (∀ t, IsNN (Ld t)) ∧
        ((Circuit.depth Ph + Circuit.depth Fin' +
            ∑ t ∈ Finset.range (2 * (d.N * (m + 1)) + L ⟨0, hD⟩), Circuit.depth (Ld t) : ℕ) : ℝ)
          ≤ C * M ∧
        ((Circuit.size Ph + Circuit.size Fin' +
            ∑ t ∈ Finset.range (2 * (d.N * (m + 1)) + L ⟨0, hD⟩), Circuit.size (Ld t) : ℕ) : ℝ)
          ≤ C * ((∏ j, L j : ℕ) : ℝ) * M ∧
        ∀ (y : Site L × Fin Ks → Bool) (z₀ : Anc L (Ks + Kw) → Bool),
          (∀ (s : Site L) (k : Fin Ks), z₀ (s, Fin.castAdd Kw k) = y (s, k)) →
          (∀ (s : Site L) (k : Fin Kw), z₀ (s, Fin.natAdd Ks k) = false) →
          ∀ z : d.Label,
            (∀ u, (z u).1 = y (pos (u, .inl ())) ∧
              (z u).2.1 = e (fun i => y (pos (u, .inr (.inl i)))) ∧
              ∀ β : Fin d.m, ((z u).2.2 : ℕ).testBit β = y (pos (u, .inr (.inr (.inl β))))) →
          ∃ S : ℕ → (Anc L (Ks + Kw) → Bool),
            S 0 = z₀ ∧
            (∀ (u : Wire L q (Ks + Kw) → Bool) (dq : Dat L q → Bool),
              Circuit.matrix Ph u (Sum.elim dq z₀) =
                if u = Sum.elim dq z₀ then
                  ∏ v : Fin d.N, ∏ k : Fin (d.m + 3),
                    if d.IsActive z v ∧ (z v).1 = true then
                      Dph (if k.val = 0 then (d.fJ (z v).2.2 : ℂ)
                          else if k.val = 1 then (d.gam (d.btil z v) : ℂ)
                          else if k.val = 2 then d.χ (z v).2.1
                          else if ((z v).2.2 : ℕ).testBit (k.val - 3) then
                            d.zfac (z v).2.1 (k.val - 3) else 1)
                        (y (pos (v, .inr (.inr (.inr k))))) (y (pos (v, .inr (.inr (.inr k)))))
                    else 1
                else 0) ∧
            (∀ t < 2 * (d.N * (m + 1)) + L ⟨0, hD⟩,
              ∀ (u : Wire L q (Ks + Kw) → Bool) (dq : Dat L q → Bool),
                Circuit.matrix (Ld t) u (Sum.elim dq (S t)) =
                  if u = Sum.elim dq (S (t + 1)) then 1 else 0) ∧
            (∀ (u : Wire L q (Ks + Kw) → Bool) (dq : Dat L q → Bool),
              Circuit.matrix Fin' u (Sum.elim dq (S (2 * (d.N * (m + 1)) + L ⟨0, hD⟩))) =
                if u = Sum.elim dq z₀ then 1 else 0) ∧
            ∀ t < 2 * (d.N * (m + 1)) + L ⟨0, hD⟩,
              (∀ s : Site L, S (t + 1) (s, Fin.natAdd Ks scr) = false) ∧
              (∀ l : Fin d.A, S (t + 1) (x l, Fin.natAdd Ks (flg l)) = true ↔
                ∃ v : Fin d.N, t = 2 * (v.val * (m + 1)) + (x l ⟨0, hD⟩ : ℕ) / w₀ ∧
                  d.IsActive z v ∧ (z v).1 = true ∧ (z v).2.1 = l) ∧
              (∀ (s : Site L) (k : Fin m), S (t + 1) (s, Fin.natAdd Ks (fctl k)) = true ↔
                ∃ v : Fin d.N, t = 2 * (v.val * (m + 1) + (k.val + 1)) + (s ⟨0, hD⟩ : ℕ) / w₀ ∧
                  d.IsActive z v ∧ (z v).1 = false) := by sorry

end OptLocalHamSim
