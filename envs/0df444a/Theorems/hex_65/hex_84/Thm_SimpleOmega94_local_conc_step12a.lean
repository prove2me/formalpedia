-- Prove2me | Theorems.hex_65.hex_84.Thm_SimpleOmega94_local_conc_step12a
-- name    : SimpleOmega94.local_conc_step12a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T04:01:31.664731+00:00
-- url     : https://prove2.me/theorems/6584f2a6-82ae-5e3b-b48d-75425e1aa049
-- title:
--   Local Arity Concentration Step 12a: Nonvanishing xi-Pfaffian Field, Cascade Arithmetic, and F2 Sign Ledger
-- statement:
--   We establish three foundational algebraic and combinatorial ingredients for the initial three-layer planted-state construction (Step 12) in the proof of Lemma 7.5 (local arity concentration):
--
--   1. **Nonvanishing $\xi$-Pfaffian finite field extension:** For every prime $p$ and integers $s_{\mathrm{other}}, \nu, e_P, e_b \ge 0$, there exist a finite extension $k_1 / \mathbb{F}_p$ of degree
--      $$[k_1 : \mathbb{F}_p] \le \lfloor \log_p(s_{\mathrm{other}} + \nu + \nu \cdot 2^\nu + 3) \rfloor + 2$$
--      and an injection $\mathrm{pts} : \{0,\dots,s_{\mathrm{other}}+\nu-1\} \hookrightarrow k_1$ whose tail $\xi_\kappa = \mathrm{pts}(s_{\mathrm{other}} + \kappa)$ ($\kappa \in \{0,\dots,\nu-1\}$) satisfies
--      $$\operatorname{Pf}\!\bigl(C(\xi)|_{T}\bigr) \neq 0, \qquad \operatorname{Pf}\!\bigl(C(\xi^{p^{e_b}})|_{T}\bigr) \neq 0, \qquad \operatorname{Pf}\!\bigl(C(\xi^{p^{e_P}})|_{T}\bigr) \neq 0$$
--      for every even-cardinality subset $T \subseteq \{0,\dots,\nu-1\}$, where $C(z)$ denotes the Cauchy pairing kernel matrix at ground mode $m = 0$.
--
--   2. **Cascade width, energy, and expiration arithmetic:** Under the Step-12 cascade parameter regime ($g, \ell_{\mathrm{ar}} \ge 1$, $D \ge \max(1000(g+1)^2 + 10000, 4 \cdot 10^{10})$, $c = 2(\ell_{\mathrm{ar}}+1)+25$, $M_{\mathrm{ch}} = D^{2(\ell_{\mathrm{ar}}+1)+10}$, $a_{\mathrm{sc}} = F^3$, $R = R_{\mathrm{blk}} M_{\mathrm{ch}} b$ with $b = F P$, $H_{\mathrm{en}} = R a_{\mathrm{sc}}^2$, $w_{\min} = \lceil T / D^c \rceil$, $E_{\mathrm{cell,cap}} = (1 + 5g)(g+1)\cdot 700000\, D^2 H_{\mathrm{en}}$, $K_{\mathrm{mark}} = 650000\, g D^2$), we obtain:
--      - the Cauchy–Schwarz chunk-width sum bound $\sum_j (3\sqrt{r_{\mathrm{ch}} E_j} + 3) \le 3\sqrt{M_{\mathrm{ch}} r_{\mathrm{ch}} \sum_j E_j} + 3 M_{\mathrm{ch}}$;
--      - the lower bounds $1000 \le w_{\min}$ and $3 M_{\mathrm{ch}} \le w_{\min}$, together with relay-width bounds $1000(K_{\mathrm{mark}}+1)(3\sqrt{2 R_{\mathrm{blk}} b E_{\mathrm{odd}}} + 3) \le w_{\min}$ (whenever $F E_{\mathrm{odd}} \le E_{\mathrm{cell,cap}}$) and $1000(K_{\mathrm{mark}}+1)(3\sqrt{2 R_{\mathrm{blk}} E_B} + 3) \le w_{\min}$ (whenever $E_B \le P E_{\mathrm{cell,cap}}$);
--      - global accounting bounds on seam crossings $N_{\mathrm{cross}}$, hop expirations $N_{\mathrm{exp,hop}}$, heavy expirations $N_{\mathrm{exp,heavy}}$, total relay counts, and per-cell anchor energy caps; and
--      - the per-cell initial vertex energy bound $\sum_{i < m} 8 R q_i^2 \le 323208\, D^2 R a_{\mathrm{sc}}^2$ for $m \le 100 D$ vertices with $\sum_i \deg_i \le 100 D T$ and $q_i \le \lfloor \deg_i / R \rfloor + 100(g+1)D$.
--
--   3. **Universal $\mathbb{F}_2$ parity-defect bilinear sign ledger:** For any site count $S$, bit-index count $B$, and auxiliary count $\nu$, the mod-$2$ Pfaffian sign exponents arising from $H$-step (seam-crossing), $K$-step (arrival), and $O$-step (odd-parity) exchanges factorize universally into $\mathbb{F}_2$-bilinear forms $Q(\mathrm{vec}_P, \mathrm{vec}_P) + L(\mathrm{vec}_P, \mathrm{par}_A) \pmod 2$ depending only on the parity-mask tables $(dM, oMB, oMK)$ and site endpoints, satisfying exact XOR-additivity and mod-$2$ seam telescoping.
--
--   Together, these three components supply the finite-field evaluation points, quantitative budget inequalities, and sign-bookkeeping primitives required to plant the three-layer Cauchy-Pfaffian state in Step 12.

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 12a (Nonvanishing `ξ`-Pfaffian finite field `k₁`, cascade width/energy/
expiration arithmetic, and universal `𝔽₂` parity-defect sign ledger):**
Exports parts (12a), (12b), and (12c) of Step 12 as a standalone fast-verifying module:
- **(12a)** Fixed finite extension `k₁ / ZMod p` with injective `pts : Fin (s_other + ν) → k₁`
  whose `ξ`-tail has nonvanishing even-subset Cauchy Pfaffians at `ξ`, `ξ^{p^{e_b}}`, and
  `ξ^{p^{e_P}}`.
- **(12b)** Cauchy-Schwarz chunk width sum, `K_mark = 650000 * g * D^2` `A_odd`/`B` relay-width
  bounds (`≤ w_min / 1000`), `w_min` lower bounds, global `N_cross` / `N_exp_hop` / `N_exp_heavy` /
  `nRelays` bounds, and per-cell initial-energy & anchor-energy-cap inequalities.
- **(12c)** Universal `𝔽₂` parity-defect bilinear sign-factorization ledger (`H`, `K`, `O` steps +
  telescoping seam parity). -/
theorem local_conc_step12a :
    -- (12a) Nonvanishing `ξ`-Pfaffian point selection over a fixed finite extension `k₁ / ZMod p`
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (s_other ν e_P e_b : ℕ),
      ∃ (k₁ : Type) (_instF : Field k₁) (_instFin : Fintype k₁) (_instAlg : Algebra (ZMod p) k₁)
        (pts : Fin (s_other + ν) → k₁),
        Function.Injective pts ∧
        Module.finrank (ZMod p) k₁ ≤ Nat.log p (s_other + ν + ν * 2 ^ ν + 3) + 2 ∧
        let ξ : Fin ν → k₁ := fun κ => pts (Fin.natAdd s_other κ)
        (∀ T : Finset (Fin ν), T.card % 2 = 0 →
          pfaffianList (cauchyPairEntry ξ) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) ∧
        (∀ T : Finset (Fin ν), T.card % 2 = 0 →
          pfaffianList (cauchyPairEntry (fun κ => (ξ κ) ^ (p ^ e_b)))
            ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) ∧
        (∀ T : Finset (Fin ν), T.card % 2 = 0 →
          pfaffianList (cauchyPairEntry (fun κ => (ξ κ) ^ (p ^ e_P)))
            ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0)) ∧
    -- (12b) Cascade arithmetic package: Cauchy-Schwarz chunk sums, `K_mark` widths, `N_cross`/`N_exp`/cap bounds
    ((∀ (M_ch r_ch : ℕ) (E : Fin M_ch → ℕ),
        (∑ j : Fin M_ch, (3 * Nat.sqrt (r_ch * E j) + 3)) ≤
          3 * Nat.sqrt (M_ch * r_ch * ∑ j : Fin M_ch, E j) + 3 * M_ch) ∧
     (∀ (g ℓ_ar D F b P M_ch T R_blk : ℕ),
        1 ≤ g → 1 ≤ ℓ_ar → max (1000 * (g + 1) ^ 2 + 10000) (4 * 10 ^ 10) ≤ D →
        let c : ℕ := 2 * (ℓ_ar + 1) + 25
        let a_sc : ℕ := F ^ 3
        let R' : ℕ := R_blk * M_ch
        let R : ℕ := R' * b
        let H_en : ℕ := R * a_sc ^ 2
        let w_min : ℕ := (T + D ^ c - 1) / D ^ c
        let E_cell_cap : ℕ := (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en
        let K_mark : ℕ := 650000 * g * D ^ 2
        M_ch = D ^ (2 * (ℓ_ar + 1) + 10) →
        max (D ^ (1000 * (ℓ_ar + 2))) (10000 * (g + 1) * D) ≤ F →
        1 ≤ R_blk → 1 ≤ b → b = F * P →
        R * a_sc ≤ T →
        2 * a_sc * b * M_ch * D ^ c ≤ T →
        1000 ≤ w_min ∧
        3 * M_ch ≤ w_min ∧
        (∀ E_odd : ℕ, F * E_odd ≤ E_cell_cap →
          1000 * (K_mark + 1) * (3 * Nat.sqrt (2 * (R_blk * b) * E_odd) + 3) ≤ w_min) ∧
        (∀ E_B : ℕ, E_B ≤ P * E_cell_cap →
          1000 * (K_mark + 1) * (3 * Nat.sqrt (2 * R_blk * E_B) + 3) ≤ w_min)) ∧
     (∀ (g D W T H_en N_cross N_exp_hop N_exp_heavy nOcc : ℕ),
        1 ≤ g → 1 ≤ T → max (1000 * (g + 1) ^ 2 + 10000) (4 * 10 ^ 10) ≤ D →
        T * N_cross ≤ 17688 * D * W →
        D ^ 4 * N_exp_hop ≤ N_cross →
        T * (N_exp_heavy * (5 * g * 500000 * D ^ 2)) ≤ (1 + 5 * g) * 168 * W →
        nOcc ≤ W / (D * T) →
        (W < D * T → N_cross = 0) →
        let E_cell_cap : ℕ := (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en
        nOcc + N_exp_hop + N_exp_heavy ≤ 2 * (W / (D * T)) ∧
        T * (N_exp_hop * ((2 * g + 1) * 1650000 * D ^ 2 * H_en)) ≤ (1 + 5 * g) * W * H_en ∧
        N_cross + g * (W / (D * T)) ≤ 650000 * g * D * (W / T) ∧
        ((2 * g + 1) * 1150000 * D ^ 2 + g * 650000 * D ^ 2 + 323208 * D ^ 2 + 100 * D + 2) * H_en ≤ E_cell_cap ∧
        (1 + 5 * g) * (323208 * D ^ 2 + 100 * D + 2 + g * 650000 * D ^ 2) * H_en ≤ E_cell_cap) ∧
     (∀ (g D R T a_sc m : ℕ) (degV qV : Fin m → ℕ),
        1 ≤ g → 1 ≤ D → 1 ≤ R → 1 ≤ T → 1 ≤ a_sc →
        T ≤ 2 * R * a_sc → 10000 * (g + 1) * D ≤ a_sc →
        m ≤ 100 * D →
        (∑ i : Fin m, degV i) ≤ 100 * D * T →
        (∀ i : Fin m, qV i ≤ degV i / R + 100 * (g + 1) * D) →
        (∑ i : Fin m, 8 * R * (qV i) ^ 2) ≤ 323208 * D ^ 2 * (R * a_sc ^ 2))) ∧
    -- (12c) Universal `𝔽₂` parity-defect bilinear sign-factorization ledger (`H`, `K`, `O`, seam telescoping)
    (∀ (S B ν : ℕ),
      let evalB {r : ℕ} (m : Fin B → Bool) (vec_P : Fin B → Fin r → Bool) (sp : Fin r) : ℕ :=
        ∑ β : Fin B, (m β).toNat * (vec_P β sp).toNat
      let evalK {r : ℕ} (m : Fin ν → Bool) (par_A : Fin ν → Fin r → Bool) (sp : Fin r) : ℕ :=
        ∑ κ : Fin ν, (m κ).toNat * (par_A κ sp).toNat
      let evalQ {r : ℕ} (Q : Fin B → Fin B → Bool) (vec_P : Fin B → Fin r → Bool) : ℕ :=
        ∑ sp : Fin r, ∑ β₁ : Fin B, ∑ β₂ : Fin B,
          (Q β₁ β₂).toNat * (vec_P β₁ sp).toNat * (vec_P β₂ sp).toNat
      let evalL {r : ℕ} (L : Fin ν → Fin B → Bool)
          (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool) : ℕ :=
        ∑ sp : Fin r, ∑ κ : Fin ν, ∑ β : Fin B,
          (L κ β).toNat * (vec_P β sp).toNat * (par_A κ sp).toNat
      (∃ (QH : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
              Fin S → Fin S → Fin B → Fin B → Bool)
         (LH : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
              Fin S → Fin S → Fin ν → Fin B → Bool),
        ∀ (dM oMB : Fin S → Fin B → Bool) (oMK : Fin S → Fin ν → Bool) (v u : Fin S)
          (r : ℕ) (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool)
          (par_ev par_od : Fin S → Fin r → ℕ),
          (∀ w sp, par_od w sp % 2 = (evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp) % 2) →
          (∀ w sp, (par_ev w sp + par_od w sp) % 2 = evalB (dM w) vec_P sp % 2) →
          let between : Finset (Fin S) :=
            if u < v then Finset.univ.filter fun w : Fin S => u < w ∧ w < v
            else Finset.univ.filter fun w : Fin S => v < w ∧ w ≤ u
          (∑ sp : Fin r, ∑ w ∈ between,
            ((par_ev v sp % 2) * (par_ev w sp % 2) + (par_od v sp % 2) * (par_od w sp % 2))) % 2 =
          (evalQ (QH dM oMB oMK v u) vec_P + evalL (LH dM oMB oMK v u) vec_P par_A) % 2) ∧
      (∃ (QK : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
              Fin B → Fin S → Fin S → Fin B → Fin B → Bool)
         (LK : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
              Fin B → Fin S → Fin S → Fin ν → Fin B → Bool),
        ∀ (dM oMB : Fin S → Fin B → Bool) (oMK : Fin S → Fin ν → Bool)
          (β_in : Fin B) (e_arr u : Fin S)
          (r : ℕ) (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool)
          (par_ev par_od : Fin S → Fin r → ℕ),
          (∀ w sp, par_od w sp % 2 = (evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp) % 2) →
          (∀ w sp, (par_ev w sp + par_od w sp) % 2 = evalB (dM w) vec_P sp % 2) →
          let symDiff : Finset (Fin S) :=
            Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e_arr) ∨ (e_arr < w ∧ w ≤ u)
          (∑ sp : Fin r, ∑ w ∈ symDiff,
            ((vec_P β_in sp).toNat) * (par_ev w sp % 2)) % 2 =
          (evalQ (QK dM oMB oMK β_in e_arr u) vec_P + evalL (LK dM oMB oMK β_in e_arr u) vec_P par_A) % 2) ∧
      (∃ (QO : (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
              Fin B → Fin S → Fin S → Fin B → Fin B → Bool)
         (LO : (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
              Fin B → Fin S → Fin S → Fin ν → Fin B → Bool),
        ∀ (oMB : Fin S → Fin B → Bool) (oMK : Fin S → Fin ν → Bool)
          (β_od : Fin B) (e_seam u_O : Fin S)
          (r : ℕ) (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool)
          (par_od : Fin S → Fin r → ℕ),
          (∀ w sp, par_od w sp % 2 = (evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp) % 2) →
          let symDiff : Finset (Fin S) :=
            Finset.univ.filter fun w : Fin S => (u_O < w ∧ w ≤ e_seam) ∨ (e_seam < w ∧ w ≤ u_O)
          (∑ sp : Fin r, ∑ w ∈ symDiff,
            ((vec_P β_od sp).toNat) * (par_od w sp % 2)) % 2 =
          (evalQ (QO oMB oMK β_od e_seam u_O) vec_P + evalL (LO oMB oMK β_od e_seam u_O) vec_P par_A) % 2) ∧
      (∀ (m₁ m₂ : Fin B → Bool) (r : ℕ) (vec_P : Fin B → Fin r → Bool) (sp : Fin r),
        evalB (fun β => xor (m₁ β) (m₂ β)) vec_P sp % 2 =
          (evalB m₁ vec_P sp + evalB m₂ vec_P sp) % 2) ∧
      (∀ (m₁ m₂ : Fin ν → Bool) (r : ℕ) (par_A : Fin ν → Fin r → Bool) (sp : Fin r),
        evalK (fun κ => xor (m₁ κ) (m₂ κ)) par_A sp % 2 =
          (evalK m₁ par_A sp + evalK m₂ par_A sp) % 2) ∧
      (∀ (Q₁ Q₂ : Fin B → Fin B → Bool) (r : ℕ) (vec_P : Fin B → Fin r → Bool),
        evalQ (fun β₁ β₂ => xor (Q₁ β₁ β₂) (Q₂ β₁ β₂)) vec_P % 2 =
          (evalQ Q₁ vec_P + evalQ Q₂ vec_P) % 2) ∧
      (∀ (L₁ L₂ : Fin ν → Fin B → Bool) (r : ℕ)
          (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool),
        evalL (fun κ β => xor (L₁ κ β) (L₂ κ β)) vec_P par_A % 2 =
          (evalL L₁ vec_P par_A + evalL L₂ vec_P par_A) % 2) ∧
      (∀ (p₀ p_fin p_sum : ℕ),
        p_fin % 2 = (p₀ + p_sum) % 2 → p₀ % 2 = (p_fin + p_sum) % 2)) := by
  sorry

end SimpleOmega94
