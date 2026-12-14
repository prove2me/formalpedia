-- Prove2me | Theorems.hex_cf.hex_4d.Thm_SimpleOmega94_compression_dyadic_router
-- name    : SimpleOmega94.compression_dyadic_router
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T21:46:29.570466+00:00
-- url     : https://prove2.me/theorems/cf4d7884-3c12-555a-83d0-a02bf552b75a
-- title:
--   Compression Dyadic Router: Dyadic Slot Allocation, Dyadic Universal Seat-Pool Compiler, and Keyed Chunk Matching
-- statement:
--   This theorem establishes the dyadic bucket slot-allocation engine, the dyadic universal seat-pool compiler, and the global keyed active-chunk stream equivalence for Step 2 of Proposition 7.6 (`SimpleOmega94.network_compression`). There exists an absolute constant $C_{\mathrm{dy}} \ge 1$ such that:
--
--   1. **Dyadic bucket slot allocation (`dyadicSlotFun`):** For any $P, L_{\mathrm{dy}}, C_{\mathrm{tot}}, B_c, B_b, B_p \in \mathbb{N}$ with $2^{L_{\mathrm{dy}}} < 2^{B_c}$, $L_{\mathrm{dy}} < 2^{B_b}$, and $P \le 2^{B_p}$, define static bucket slot counts $N_b(0) := P$ and $N_b(b) := \min(P, \lfloor 2 C_{\mathrm{tot}} / 2^b \rfloor)$ for $1 \le b \le L_{\mathrm{dy}}$, with canonical bucket $\mathrm{dyBucket}(c) := \min(L_{\mathrm{dy}}, \lceil \log_2 c \rceil)$ (and $0$ for $c \le 1$). Then:
--      - *(1a) Capacity and chunk-count bounds:* Total dyadic capacity obeys $\sum_{b=0}^{L_{\mathrm{dy}}} 2^b N_b(b) \le P + 2 L_{\mathrm{dy}} C_{\mathrm{tot}}$, and for every chunk width $w \ge 1$,
--        $$
--        \left(\sum_{b=0}^{L_{\mathrm{dy}}} N_b(b) \left\lceil \frac{2^b}{w} \right\rceil\right) w \;\le\; P + 2 L_{\mathrm{dy}} C_{\mathrm{tot}} + (L_{\mathrm{dy}} + 1) P w.
--        $$
--      - *(1b) Uniqueness of canonical slot assignment:* For every feasible charge profile $\mathrm{charge} : \mathrm{Fin}\,P \to \mathbb{N}$ with $\mathrm{charge}(y) \le 2^{L_{\mathrm{dy}}}$ and $\sum_y \mathrm{charge}(y) \le C_{\mathrm{tot}}$, there exists a **unique** tuple $(b_y, s_y, \mathrm{occ}, \mathrm{proc}, \mathrm{chg})$ assigning every processor $y$ to bucket $\mathrm{dyBucket}(\mathrm{charge}(y))$ and a prefix-monotone occupied slot $s_y(y) < N_b(b_y(y))$ (ordered by increasing processor index within each bucket, with unused slots zeroed).
--      - *(1c) Trivalent indicator network:* Over every field $K$, the indicator `dyadicSlotFun` of this canonical slot-assignment predicate has network volume
--        $$
--        \mathrm{vol}_K(\mathrm{dyadicSlotFun}) \;\le\; C_{\mathrm{dy}} \cdot 2^{k_{\mathrm{dy}}} (k_{\mathrm{dy}} + 1)^2 \bigl(B_c + B_p + (L_{\mathrm{dy}} + 1)(B_b + 1) + k_{\mathrm{dy}} + 2\bigr),
--        $$
--        where $k_{\mathrm{dy}} := \max(1, \lceil \log_2(P + \sum_b N_b(b)) \rceil)$.
--
--   2. **Dyadic-slot universal seat-pool compiler:** Given $K_{\mathrm{seat}}$ universal seat tables $W_{\mathrm{seat}}(r)$ ($1 \le u_{\mathrm{seat}}(r) < 2^{B_p}$) and per-bucket seat pools $(S_b(b), \mathrm{seatKind}_b(b))$ whose port totals satisfy $\sum_s u_{\mathrm{seat}}(\mathrm{seatKind}_b(b, s)) \le M_{\mathrm{mul}} \cdot 2^b$, there is a single concrete tensor network $\mathcal{N}$ over $K$ whose only vertices of degree $> 3$ are exact instances of $W_{\mathrm{seat}}(r)$, evaluating identically to $\prod_{b, \mathrm{sl}} \mathrm{slotEval}(b, \mathrm{sl})$ (the product of the single-slot `seatPoolNet` evaluations across all buckets and slots), with total size
--      $$
--      \mathcal{N}.\mathrm{size} \;\le\; C_{\mathrm{dy}} (M_{\mathrm{mul}} + 1) (K_{\max} + 1)^2 (B_v + B_p + K_{\max} + 2) (P + 2 L_{\mathrm{dy}} C_{\mathrm{tot}})
--      $$
--      where $K_{\max} := L_{\mathrm{dy}} + \lceil \log_2(M_{\mathrm{mul}} + 1) \rceil + 2$. Moreover, allocating $\lfloor \mathrm{cap} / u_{\mathrm{seat}}(r) \rfloor$ copies of each seat kind $r$ satisfies the port-cap hypothesis with $M_{\mathrm{mul}} = K_{\mathrm{seat}}$ and accommodates every local multiplicity vector with $\sum_r m(r) u_{\mathrm{seat}}(r) \le \mathrm{cap}$.
--
--   3. **Global keyed active-chunk stream equivalence:** Whenever active source records carry pairwise distinct $B_k$-bit keys, the active bijection predicate (matching full `(key, payload)` records across active sources and active destinations) is equivalent to distinct active destination keys together with exact key-and-payload matching in both directions.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Dyadic Bucket Slot Allocation, Dyadic Universal Seat-Pool Compilation, and Global Keyed
Wide-Chunk Routing (`compression_dyadic_router`):**
There exists an absolute constant `C_dy ≥ 1` such that:
1. **Dyadic bucket slot allocation (`dyadicSlotFun`):** For any `P, L_dy, C_tot, B_c, B_b, B_p : ℕ`
   with `2 ^ L_dy < 2 ^ B_c`, `L_dy < 2 ^ B_b`, `P ≤ 2 ^ B_p`, static slot counts
   `N_b b := if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1)`:
   - `(1a)` Total dyadic capacity satisfies `∑ b, 2 ^ b.1 * N_b b ≤ P + 2 * L_dy * C_tot`, and for
     any chunk width `w ≥ 1`, `(∑ b, N_b b * ((2 ^ b.1 + w - 1) / w)) * w ≤ P + 2 * L_dy * C_tot + (L_dy + 1) * P * w`.
   - `(1b)` For every `charge : Fin P → ℕ` with `(∀ y, charge y ≤ 2 ^ L_dy)` and `∑ y, charge y ≤ C_tot`,
     there exists a unique canonical slot assignment `(b_y, s_y, occ, proc, chg)` satisfying the
     dyadic prefix-monotone matching predicate (with `charge y ≤ 2 ^ (b_y y)` and `s_y y < N_b`).
   - `(1c)` Over every field `K`, the trivalent network volume of the exact indicator `dyadicSlotFun`
     of this canonical slot assignment predicate is
     `≤ C_dy * 2 ^ k_dy * (k_dy + 1) ^ 2 * (B_c + B_p + (L_dy + 1) * (B_b + 1) + k_dy + 2)`
     where `k_dy := max 1 (Nat.clog 2 (P + ∑ b, N_b b))`.
2. **Dyadic-slot universal seat-pool compiler (`dyadicSeatPoolNet`):** Given `K_seat` universal
   seat tables `W_seat r` (`1 ≤ u_seat r < 2 ^ B_p`), bucket slot counts `N_b`, and per-bucket seat
   pools `(S_b b, seatKind_b b)` whose port sum satisfies `∑ s, u_seat (seatKind_b b s) ≤ M_mul * 2 ^ b.1`,
   there is ONE concrete `TensorNet K totIn` whose only vertices of degree `> 3` are exact instances
   of `W_seat r`, evaluating to the product of the single-slot `seatPoolNet` evaluations across all
   `(b, slot)`, of total size
   `≤ C_dy * (M_mul + 1) * (K_max + 1) ^ 2 * (B_v + B_p + K_max + 2) * (P + 2 * L_dy * C_tot)`
   where `K_max := L_dy + Nat.clog 2 (M_mul + 1) + 2`.
   Moreover, the canonical per-bucket seat pool allocating `2 ^ b.1 / u_seat r` seats of each kind `r`
   satisfies the port-cap hypothesis with `M_mul = K_seat` and accommodates any local multiplicity
   vector `m : Fin K_seat → ℕ` with `∑ r, m r * u_seat r ≤ 2 ^ b.1`.
3. **Global keyed active-chunk stream equivalence (`activeBijFun` with distinct active source keys):**
   Whenever the active source keys `(key_out i)` are pairwise distinct, the `activeBijFun` predicate
   (from `compression_prep` Part 5) is equivalent to the exact 1-to-1 keyed matching predicate
   (distinct active destination keys + exact key/payload bijection between active sources and active
   destinations), and for any `hWide`-bounded `bijFun` yields the wide chunk-routing volume bound. -/
theorem compression_dyadic_router :
    ∃ C_dy : ℕ, 1 ≤ C_dy ∧
      -- =======================================================================
      -- PART 1: Dyadic bucket slot allocation (capacity, uniqueness, network)
      -- =======================================================================
      (∀ (P L_dy C_tot B_c B_b B_p : ℕ),
        2 ^ L_dy < 2 ^ B_c → L_dy < 2 ^ B_b → P ≤ 2 ^ B_p →
        let N_b (b : Fin (L_dy + 1)) : ℕ :=
          if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1)
        let dyBucket (c : ℕ) : Fin (L_dy + 1) :=
          ⟨min L_dy (if c ≤ 1 then 0 else Nat.clog 2 c), by omega⟩
        let totSlots : ℕ := ∑ b : Fin (L_dy + 1), N_b b
        let slotOff (b : Fin (L_dy + 1)) : ℕ :=
          ∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then N_b b' else 0
        -- (1a) Capacity and chunk-count bounds
        (∑ b : Fin (L_dy + 1), 2 ^ b.1 * N_b b) ≤ P + 2 * L_dy * C_tot ∧
        (∀ w : ℕ, 1 ≤ w →
          (∑ b : Fin (L_dy + 1), N_b b * ((2 ^ b.1 + w - 1) / w)) * w ≤
            P + 2 * L_dy * C_tot + (L_dy + 1) * P * w) ∧
        -- (1b) Unique canonical slot assignment for every feasible `charge : Fin P → ℕ`
        (∀ charge : Fin P → ℕ,
          (∀ y : Fin P, charge y ≤ 2 ^ L_dy) →
          (∑ y : Fin P, charge y) ≤ C_tot →
          ∃! data :
              (Fin P → ℕ) × (Fin P → ℕ) ×
              (∀ b : Fin (L_dy + 1), Fin (N_b b) → Bool) ×
              (∀ b : Fin (L_dy + 1), Fin (N_b b) → ℕ) ×
              (∀ b : Fin (L_dy + 1), Fin (N_b b) → ℕ),
            let b_y := data.1
            let s_y := data.2.1
            let occ := data.2.2.1
            let proc := data.2.2.2.1
            let chg := data.2.2.2.2
            (∀ y : Fin P, b_y y = (dyBucket (charge y)).1 ∧ s_y y < N_b (dyBucket (charge y))) ∧
            (∀ y₁ y₂ : Fin P, b_y y₁ = b_y y₂ → s_y y₁ = s_y y₂ → y₁ = y₂) ∧
            (∀ y : Fin P,
              ∃ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                occ b s = true ∧ b.1 = b_y y ∧ s.1 = s_y y ∧
                proc b s = y.1 ∧ chg b s = charge y) ∧
            (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
              occ b s = true →
                ∃ y : Fin P, b_y y = b.1 ∧ s_y y = s.1 ∧
                  proc b s = y.1 ∧ chg b s = charge y) ∧
            (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
              occ b s = false → proc b s = 0 ∧ chg b s = 0) ∧
            (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) (hs : s.1 + 1 < N_b b),
              occ b ⟨s.1 + 1, hs⟩ = true →
                occ b s = true ∧ proc b s < proc b ⟨s.1 + 1, hs⟩)) ∧
        -- (1c) Trivalent indicator network for `dyadicSlotFun` over every field `K`
        (∀ (K : Type) [Field K],
          let procRecW : ℕ := B_c + B_b + B_p
          let slotRecW : ℕ := 1 + B_p + B_c
          let totIn : ℕ := P * procRecW + totSlots * slotRecW
          let k_dy : ℕ := max 1 (Nat.clog 2 (P + totSlots))
          let dyadicSlotFun : (Fin totIn → Bool) → K := fun x =>
            let charge (y : Fin P) : ℕ :=
              bitsToNat fun i : Fin B_c =>
                x ⟨y.1 * procRecW + i.1, by
                  have h1 : (y.1 + 1) * procRecW ≤ P * procRecW :=
                    Nat.mul_le_mul_right procRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procRecW] at h1 ⊢; omega⟩
            let b_y (y : Fin P) : ℕ :=
              bitsToNat fun i : Fin B_b =>
                x ⟨y.1 * procRecW + B_c + i.1, by
                  have h1 : (y.1 + 1) * procRecW ≤ P * procRecW :=
                    Nat.mul_le_mul_right procRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procRecW] at h1 ⊢; omega⟩
            let s_y (y : Fin P) : ℕ :=
              bitsToNat fun i : Fin B_p =>
                x ⟨y.1 * procRecW + B_c + B_b + i.1, by
                  have h1 : (y.1 + 1) * procRecW ≤ P * procRecW :=
                    Nat.mul_le_mul_right procRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procRecW] at h1 ⊢; omega⟩
            let hOffLt : ∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                slotOff b + s.1 < totSlots := fun b s => by
              have hsplit : totSlots =
                  (∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then N_b b' else 0) +
                  (∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then N_b b' else 0) := by
                dsimp only [totSlots]
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun b' _ => ?_
                split_ifs <;> omega
              have hge : N_b b ≤ ∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then N_b b' else 0 := by
                have hmem : b ∈ (Finset.univ : Finset (Fin (L_dy + 1))) := Finset.mem_univ b
                have h1 := Finset.single_le_sum
                  (f := fun b' : Fin (L_dy + 1) => if ¬ (b'.1 < b.1) then N_b b' else 0)
                  (fun _ _ => Nat.zero_le _) hmem
                simpa using h1
              dsimp only [slotOff]; omega
            let occ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : Bool :=
              x ⟨P * procRecW + (slotOff b + s.1) * slotRecW, by
                have hlt := hOffLt b s
                have h1 : (slotOff b + s.1 + 1) * slotRecW ≤ totSlots * slotRecW :=
                  Nat.mul_le_mul_right slotRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
            let proc (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : ℕ :=
              bitsToNat fun i : Fin B_p =>
                x ⟨P * procRecW + (slotOff b + s.1) * slotRecW + 1 + i.1, by
                  have hlt := hOffLt b s
                  have h1 : (slotOff b + s.1 + 1) * slotRecW ≤ totSlots * slotRecW :=
                    Nat.mul_le_mul_right slotRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
            let chg (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : ℕ :=
              bitsToNat fun i : Fin B_c =>
                x ⟨P * procRecW + (slotOff b + s.1) * slotRecW + 1 + B_p + i.1, by
                  have hlt := hOffLt b s
                  have h1 : (slotOff b + s.1 + 1) * slotRecW ≤ totSlots * slotRecW :=
                    Nat.mul_le_mul_right slotRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotRecW] at h1 ⊢; omega⟩
            if (∀ y : Fin P, charge y ≤ 2 ^ L_dy ∧ b_y y = (dyBucket (charge y)).1 ∧
                  s_y y < N_b (dyBucket (charge y))) ∧
               (∀ y₁ y₂ : Fin P, b_y y₁ = b_y y₂ → s_y y₁ = s_y y₂ → y₁ = y₂) ∧
               (∀ y : Fin P,
                 ∃ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                   occ b s = true ∧ b.1 = b_y y ∧ s.1 = s_y y ∧
                   proc b s = y.1 ∧ chg b s = charge y) ∧
               (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                 occ b s = true →
                   ∃ y : Fin P, b_y y = b.1 ∧ s_y y = s.1 ∧
                     proc b s = y.1 ∧ chg b s = charge y) ∧
               (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                 occ b s = false → proc b s = 0 ∧ chg b s = 0) ∧
               (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) (hs : s.1 + 1 < N_b b),
                 occ b ⟨s.1 + 1, hs⟩ = true →
                   occ b s = true ∧ proc b s < proc b ⟨s.1 + 1, hs⟩)
            then 1 else 0
          netVol K dyadicSlotFun ≤
            C_dy * 2 ^ k_dy * (k_dy + 1) ^ 2 *
              (B_c + B_p + (L_dy + 1) * (B_b + 1) + k_dy + 2))) ∧
      -- =======================================================================
      -- PART 2: Dyadic-slot universal seat-pool compiler
      -- =======================================================================
      (∀ (K : Type) [Field K] (K_seat : ℕ)
        (u_seat : Fin K_seat → ℕ)
        (W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K)
        (_hPos : ∀ r : Fin K_seat, 1 ≤ u_seat r)
        (P L_dy C_tot B_v B_p M_mul : ℕ)
        (_hBp : ∀ r : Fin K_seat, u_seat r < 2 ^ B_p)
        (S_b : Fin (L_dy + 1) → ℕ)
        (seatKind_b : ∀ b : Fin (L_dy + 1), Fin (S_b b) → Fin K_seat)
        (_hPortCap : ∀ b : Fin (L_dy + 1),
          (∑ s : Fin (S_b b), u_seat (seatKind_b b s)) ≤ M_mul * 2 ^ b.1),
        let N_b (b : Fin (L_dy + 1)) : ℕ :=
          if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1)
        let inRecW : ℕ := 1 + (B_v + B_p) + 1
        let seatMetaW : ℕ := 1 + B_v + B_p
        let slotInW (b : Fin (L_dy + 1)) : ℕ := 2 ^ b.1 * inRecW + S_b b * seatMetaW
        let totIn : ℕ := ∑ b : Fin (L_dy + 1), N_b b * slotInW b
        let bOff (b : Fin (L_dy + 1)) : ℕ :=
          ∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then N_b b' * slotInW b' else 0
        let K_max : ℕ := L_dy + Nat.clog 2 (M_mul + 1) + 2
        ∃ N : TensorNet K totIn,
          (∀ v : Fin N.numVerts,
            N.deg v ≤ 3 ∨
            ∃ (r : Fin K_seat) (hdeg : N.deg v = u_seat r),
              ∀ y : Fin (N.deg v) → Bool,
                N.table v y = W_seat r (fun q => y (Fin.cast hdeg.symm q))) ∧
          (∀ x : Fin totIn → Bool,
            let slotSlice (b : Fin (L_dy + 1)) (sl : Fin (N_b b)) (p : Fin (slotInW b)) : Bool :=
              x ⟨bOff b + sl.1 * slotInW b + p.1, by
                have hsplit : totIn =
                    (∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then N_b b' * slotInW b' else 0) +
                    (∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then N_b b' * slotInW b' else 0) := by
                  dsimp only [totIn]; rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun b' _ => ?_; split_ifs <;> omega
                have hge : N_b b * slotInW b ≤
                    ∑ b' : Fin (L_dy + 1), if ¬ (b'.1 < b.1) then N_b b' * slotInW b' else 0 := by
                  have h1 := Finset.single_le_sum
                    (f := fun b' : Fin (L_dy + 1) => if ¬ (b'.1 < b.1) then N_b b' * slotInW b' else 0)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
                  simpa using h1
                have hmul : (sl.1 + 1) * slotInW b ≤ N_b b * slotInW b :=
                  Nat.mul_le_mul_right (slotInW b) (by omega)
                rw [Nat.add_mul, one_mul] at hmul
                dsimp only [bOff]; omega⟩
            let slotEval (b : Fin (L_dy + 1)) (sl : Fin (N_b b)) : K :=
              let xs := slotSlice b sl
              let actIn (i : Fin (2 ^ b.1)) : Bool :=
                xs ⟨i.1 * inRecW, by
                  have h1 : (i.1 + 1) * inRecW ≤ 2 ^ b.1 * inRecW :=
                    Nat.mul_le_mul_right inRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, inRecW] at h1 ⊢; omega⟩
              let keyIn (i : Fin (2 ^ b.1)) : ℕ :=
                bitsToNat fun q : Fin (B_v + B_p) =>
                  xs ⟨i.1 * inRecW + 1 + q.1, by
                    have h1 : (i.1 + 1) * inRecW ≤ 2 ^ b.1 * inRecW :=
                      Nat.mul_le_mul_right inRecW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, inRecW] at h1 ⊢; omega⟩
              let bitIn (i : Fin (2 ^ b.1)) : Bool :=
                xs ⟨i.1 * inRecW + 1 + (B_v + B_p), by
                  have h1 : (i.1 + 1) * inRecW ≤ 2 ^ b.1 * inRecW :=
                    Nat.mul_le_mul_right inRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, inRecW] at h1 ⊢; omega⟩
              let actSeat (s : Fin (S_b b)) : Bool :=
                xs ⟨2 ^ b.1 * inRecW + s.1 * seatMetaW, by
                  have h1 : (s.1 + 1) * seatMetaW ≤ S_b b * seatMetaW :=
                    Nat.mul_le_mul_right seatMetaW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, seatMetaW] at h1 ⊢; omega⟩
              let vIdSeat (s : Fin (S_b b)) : ℕ :=
                bitsToNat fun q : Fin B_v =>
                  xs ⟨2 ^ b.1 * inRecW + s.1 * seatMetaW + 1 + q.1, by
                    have h1 : (s.1 + 1) * seatMetaW ≤ S_b b * seatMetaW :=
                      Nat.mul_le_mul_right seatMetaW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, seatMetaW] at h1 ⊢; omega⟩
              let degSeat (s : Fin (S_b b)) : ℕ :=
                bitsToNat fun q : Fin B_p =>
                  xs ⟨2 ^ b.1 * inRecW + s.1 * seatMetaW + 1 + B_v + q.1, by
                    have h1 : (s.1 + 1) * seatMetaW ≤ S_b b * seatMetaW :=
                      Nat.mul_le_mul_right seatMetaW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [slotInW, seatMetaW] at h1 ⊢; omega⟩
              let portAct (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))) : Bool :=
                actSeat s && decide (p.1 < degSeat s)
              let portKey (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))) : ℕ :=
                vIdSeat s + 2 ^ B_v * p.1
              let validMatch : Prop :=
                (∀ s : Fin (S_b b), actSeat s = true → degSeat s ≤ u_seat (seatKind_b b s)) ∧
                (∀ i₁ i₂ : Fin (2 ^ b.1), actIn i₁ = true → actIn i₂ = true →
                  keyIn i₁ = keyIn i₂ → i₁ = i₂) ∧
                (∀ s₁ s₂ : Fin (S_b b),
                  ∀ (p₁ : Fin (u_seat (seatKind_b b s₁))) (p₂ : Fin (u_seat (seatKind_b b s₂))),
                  portAct s₁ p₁ = true → portAct s₂ p₂ = true →
                  portKey s₁ p₁ = portKey s₂ p₂ →
                  (⟨s₁, p₁⟩ : Σ s : Fin (S_b b), Fin (u_seat (seatKind_b b s))) = ⟨s₂, p₂⟩) ∧
                (∀ i : Fin (2 ^ b.1), actIn i = true →
                  ∃ (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))),
                    portAct s p = true ∧ portKey s p = keyIn i) ∧
                (∀ (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))), portAct s p = true →
                  ∃ i : Fin (2 ^ b.1), actIn i = true ∧ keyIn i = portKey s p)
              let seatBits (s : Fin (S_b b)) (p : Fin (u_seat (seatKind_b b s))) : Bool :=
                if h : portAct s p = true ∧
                    ∃ i : Fin (2 ^ b.1), actIn i = true ∧ keyIn i = portKey s p then
                  bitIn (Classical.choose h.2)
                else false
              if validMatch then
                ∏ s : Fin (S_b b), W_seat (seatKind_b b s) (seatBits s)
              else 0
            N.eval x = ∏ b : Fin (L_dy + 1), ∏ sl : Fin (N_b b), slotEval b sl) ∧
          N.size ≤
            C_dy * (M_mul + 1) * (K_max + 1) ^ 2 * (B_v + B_p + K_max + 2) *
              (P + 2 * L_dy * C_tot)) ∧
      -- Canonical per-bucket universal seat pool helper (`2^b / u_seat r` copies of each kind `r`)
      (∀ (K_seat : ℕ) (u_seat : Fin K_seat → ℕ) (_hPos : ∀ r, 1 ≤ u_seat r) (cap : ℕ),
        ∃ (S_cap : ℕ) (seatKind_cap : Fin S_cap → Fin K_seat),
          (∑ s : Fin S_cap, u_seat (seatKind_cap s)) ≤ K_seat * cap ∧
          (∀ r : Fin K_seat,
            (Finset.univ.filter fun s : Fin S_cap => seatKind_cap s = r).card = cap / u_seat r) ∧
          (∀ mult : Fin K_seat → ℕ,
            (∑ r : Fin K_seat, mult r * u_seat r) ≤ cap →
            ∀ r : Fin K_seat, mult r ≤ cap / u_seat r)) ∧
      -- =======================================================================
      -- PART 3: Global keyed active-chunk stream equivalence
      -- =======================================================================
      (∀ (N_src N_dst B_k w_pay : ℕ)
        (act_out : Fin N_src → Bool)
        (key_out : Fin N_src → Fin B_k → Bool)
        (pay_out : Fin N_src → Fin w_pay → Bool)
        (act_in : Fin N_dst → Bool)
        (key_in : Fin N_dst → Fin B_k → Bool)
        (pay_in : Fin N_dst → Fin w_pay → Bool),
        (∀ i₁ i₂ : Fin N_src, act_out i₁ = true → act_out i₂ = true →
          bitsToNat (key_out i₁) = bitsToNat (key_out i₂) → i₁ = i₂) →
        let fullOut (i : Fin N_src) (q : Fin (B_k + w_pay)) : Bool :=
          if hq : q.1 < B_k then key_out i ⟨q.1, hq⟩ else pay_out i ⟨q.1 - B_k, by omega⟩
        let fullIn (j : Fin N_dst) (q : Fin (B_k + w_pay)) : Bool :=
          if hq : q.1 < B_k then key_in j ⟨q.1, hq⟩ else pay_in j ⟨q.1 - B_k, by omega⟩
        (∃ (π : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true }),
            ∀ i, fullIn (π i).1 = fullOut i.1) ↔
        ((∀ j₁ j₂ : Fin N_dst, act_in j₁ = true → act_in j₂ = true →
            bitsToNat (key_in j₁) = bitsToNat (key_in j₂) → j₁ = j₂) ∧
          (∀ i : Fin N_src, act_out i = true →
            ∃ j : Fin N_dst, act_in j = true ∧
              bitsToNat (key_in j) = bitsToNat (key_out i) ∧ pay_in j = pay_out i) ∧
          (∀ j : Fin N_dst, act_in j = true →
            ∃ i : Fin N_src, act_out i = true ∧
              bitsToNat (key_out i) = bitsToNat (key_in j) ∧ pay_out i = pay_in j))) := by
  sorry

end SimpleOmega94
