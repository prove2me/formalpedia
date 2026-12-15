-- Prove2me | Theorems.hex_82.hex_d7.Thm_SimpleOmega94_compression_step2_transport
-- name    : SimpleOmega94.compression_step2_transport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T00:26:51.80265+00:00
-- url     : https://prove2.me/theorems/82d76cd2-1c82-5d04-ad58-dfb0520ee04b
-- title:
--   Compression Step 2 Transport: Dyadic Metadata Delivery, Wide-Chunk Stream Transport, and External-Bit Relay
-- statement:
--   This theorem establishes the three global data-transport engines for Step 2 of Proposition 7.6 (`SimpleOmega94.network_compression`) over any field $K$ satisfying the wide active-chunk bijection bound `hActiveBij` (from `compression_prep` Part 5) with routing parameters $(a, C_{\mathrm{rt}}, \zeta)$ ($a \ge 2$, $C_{\mathrm{rt}}, \zeta > 0$). There exists an absolute constant $C_{\mathrm{tr}} \ge 1$ such that:
--
--   1. **Dyadic metadata delivery (`dyadicMetaDeliverFun`):** For $P$ processors each carrying a $B_c$-bit charge ($\le 2^{L_{\mathrm{dy}}}$) and $W_{\mathrm{meta}}$ metadata bits routed in $w_{\mathrm{chk}}$-bit wide chunks into static dyadic buckets $N_b(0) = P$, $N_b(b) = \min(P, \lfloor 2 C_{\mathrm{tot}} / 2^b \rfloor)$ ($1 \le b \le L_{\mathrm{dy}}$):
--      - *(1a)* For every feasible $(\mathrm{charge}, \mathrm{metaP})$ with $\sum_y \mathrm{charge}(y) \le C_{\mathrm{tot}}$, there exists a **unique** canonical slot state $(\mathrm{occ}, \mathrm{proc}, \mathrm{chg}, \mathrm{metaS})$ assigning each processor $y$ to its prefix-monotone dyadic slot $(b, s)$, copying $\mathrm{metaP}(y)$ verbatim to $\mathrm{metaS}(b, s)$, and zero-pinning unoccupied slots.
--      - *(1b)* Whenever the chunk width satisfies the wide-routing threshold $h_{\mathrm{md}}^a \le B_b + B_p + B_{\mathrm{ck}} + w_{\mathrm{chk}} + 1$, the indicator `dyadicMetaDeliverFun` has trivalent network volume bounded by the Batcher slot-allocation cost plus the wide-routing term $C_{\mathrm{rt}} M_{\mathrm{md}} (B_b + B_p + B_{\mathrm{ck}} + w_{\mathrm{chk}} + 1) h_{\mathrm{md}}^\zeta$.
--
--   2. **Global multi-slot wide-chunk stream transport (`dyadicStreamTransport`):** Given $S_{\mathrm{src}}$ variable-capacity source slots ($\mathrm{cap}_{\mathrm{src}}(i)$, $D_{\mathrm{out}}$ outgoing channels per slot) and $S_{\mathrm{dst}}$ variable-capacity destination slots ($\mathrm{cap}_{\mathrm{dst}}(j)$, $D_{\mathrm{in}}$ incoming channels per slot) communicating via $w_{\mathrm{chk}}$-bit wide chunks satisfying the wide-routing width threshold, there exists a single concrete trivalent tensor network $\mathcal{N}$ over $K$ whose evaluation on every input with pairwise-distinct positive-length source edge IDs equals the exact indicator that every source and destination bit buffer has canonical run layout and positive-length channels match $1$-to-$1$ by edge ID with identical lengths and bit streams, with size bounded explicitly by the per-slot chunk-packing cost plus the global wide-chunk bijection cost.
--
--   3. **Single-slot external-bit relay (`slotExtRelayFun`):** For a single slot of capacity $T_{\mathrm{buf}}$ receiving $D_{\mathrm{in}}$ incoming channels per cell (split into a kept prefix `inKeep` and dropped tail `inDrop`) and emitting $D_{\mathrm{out}}$ outgoing channels per cell (`outLen`), the indicator matching every cell's kept incoming bit stream $1$-to-$1$ onto its outgoing bit stream (with exact buffer layout and zero-pinning) has unconditional trivalent network volume
--      $$
--      \mathrm{vol}_K(\mathrm{slotExtRelayFun}) \;\le\; C_{\mathrm{tr}} \cdot 2^{k_{\mathrm{sr}}} (k_{\mathrm{sr}} + 1)^2 (B_c + B_{\mathrm{pos}} + k_{\mathrm{sr}} + 2).
--      $$

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Step-2 Dyadic Metadata Delivery, Global Multi-Slot Wide-Chunk Stream Transport, and
Single-Slot External-Bit Relay (`compression_step2_transport`):**
There exists an absolute constant `C_tr ≥ 1` such that over every field `K` satisfying the
wide active-chunk bijection bound `hActiveBij` (from `compression_prep` Part 5) with parameters
`(a, C_rt, ζ)`:
1. **Dyadic metadata delivery (`dyadicMetaDeliverFun`):** For `P` processors each carrying a
   `B_c`-bit charge (`≤ 2 ^ L_dy`) and `W_meta` metadata bits, there is a trivalent network
   evaluating the exact canonical dyadic-slot delivery indicator (assigning each processor `y`
   uniquely to its dyadic slot `(b, s)` and copying `metaP y` to `metaS b s`, zero-pinning
   unoccupied slots) with `∃!` slot-side uniqueness for every feasible `(charge, metaP)`.
2. **Global multi-slot wide-chunk stream transport (`dyadicStreamTransport`):** For `S_src`
   variable-capacity source slots (`cap_src i`, `D_out` channels) and `S_dst` variable-capacity
   destination slots (`cap_dst j`, `D_in` channels), there is ONE concrete trivalent network
   `N : TensorNet K totIn` whose evaluation on every input with pairwise-distinct positive-length
   source edge IDs equals the exact indicator that every source and destination bit buffer has
   canonical run layout and positive-length channels match 1-to-1 by edge ID with identical
   lengths and bit streams.
3. **Single-slot external-bit relay (`slotExtRelayFun`):** For a single slot of capacity `T_buf`
   receiving `D_in` incoming channels per cell (split into kept prefix `inKeep` and dropped tail
   `inDrop`) and emitting `D_out` outgoing channels per cell (`outLen`), the exact indicator
   matching every cell's kept incoming bits 1-to-1 to its outgoing bits has trivalent volume
   `O(2 ^ k_sr * (k_sr + 1) ^ 2 * (B_c + B_pos + k_sr + 2))`. -/
theorem compression_step2_transport :
    ∃ C_tr : ℕ, 1 ≤ C_tr ∧
      -- =======================================================================
      -- PART 1: Dyadic metadata delivery (`dyadicMetaDeliverFun`)
      -- =======================================================================
      (∀ (K : Type) [Field K] (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
        (∀ (N_src N_dst w : ℕ),
          let M : ℕ := max 1 (max N_src N_dst)
          let h_c : ℕ := max 1 (Nat.clog 2 M)
          h_c ^ a ≤ w + 1 →
          let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
            let act_out (i : Fin N_src) : Bool :=
              input ⟨i.1 * (w + 1), by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
              input ⟨i.1 * (w + 1) + 1 + b.1, by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let act_in (j : Fin N_dst) : Bool :=
              input ⟨(N_src + j.1) * (w + 1), by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
              input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            if ∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                ∀ i, pay_in (e i).1 = pay_out i.1 then 1 else 0
          (netVol K activeBijFun : ℝ) ≤
            C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
        ∀ (P L_dy C_tot B_c B_b B_p W_meta w_chk B_ck : ℕ),
          1 ≤ w_chk →
          2 ^ L_dy < 2 ^ B_c → L_dy < 2 ^ B_b → P ≤ 2 ^ B_p →
          let K_meta : ℕ := (W_meta + w_chk - 1) / w_chk
          K_meta ≤ 2 ^ B_ck →
          let N_b (b : Fin (L_dy + 1)) : ℕ :=
            if b.1 = 0 then P else min P ((2 * C_tot) / 2 ^ b.1)
          let dyBucket (c : ℕ) : Fin (L_dy + 1) :=
            ⟨min L_dy (if c ≤ 1 then 0 else Nat.clog 2 c), by omega⟩
          let totSlots : ℕ := ∑ b : Fin (L_dy + 1), N_b b
          let slotOff (b : Fin (L_dy + 1)) : ℕ :=
            ∑ b' : Fin (L_dy + 1), if b'.1 < b.1 then N_b b' else 0
          let M_md : ℕ := max 1 (max (P * K_meta) (totSlots * K_meta))
          let h_md : ℕ := max 1 (Nat.clog 2 M_md)
          h_md ^ a ≤ B_b + B_p + B_ck + w_chk + 1 →
          let k_dy : ℕ := max 1 (Nat.clog 2 (P + totSlots))
          let procW : ℕ := B_c + W_meta
          let slotW : ℕ := 1 + B_p + B_c + W_meta
          let totIn : ℕ := P * procW + totSlots * slotW
          -- (1a) Unique canonical delivered slot state for every feasible `(charge, metaP)`
          (∀ (charge : Fin P → ℕ) (metaP : Fin P → Fin W_meta → Bool),
            (∀ y : Fin P, charge y ≤ 2 ^ L_dy) →
            (∑ y : Fin P, charge y) ≤ C_tot →
            ∃! data :
                (∀ b : Fin (L_dy + 1), Fin (N_b b) → Bool) ×
                (∀ b : Fin (L_dy + 1), Fin (N_b b) → ℕ) ×
                (∀ b : Fin (L_dy + 1), Fin (N_b b) → ℕ) ×
                (∀ b : Fin (L_dy + 1), Fin (N_b b) → Fin W_meta → Bool),
              let occ := data.1
              let proc := data.2.1
              let chg := data.2.2.1
              let metaS := data.2.2.2
              ∃ (b_y s_y : Fin P → ℕ),
                (∀ y : Fin P, b_y y = (dyBucket (charge y)).1 ∧ s_y y < N_b (dyBucket (charge y))) ∧
                (∀ y₁ y₂ : Fin P, b_y y₁ = b_y y₂ → s_y y₁ = s_y y₂ → y₁ = y₂) ∧
                (∀ y : Fin P,
                  ∃ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                    occ b s = true ∧ b.1 = b_y y ∧ s.1 = s_y y ∧
                    proc b s = y.1 ∧ chg b s = charge y ∧ metaS b s = metaP y) ∧
                (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                  occ b s = true →
                    ∃ y : Fin P, b_y y = b.1 ∧ s_y y = s.1 ∧
                      proc b s = y.1 ∧ chg b s = charge y ∧ metaS b s = metaP y) ∧
                (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                  occ b s = false →
                    proc b s = 0 ∧ chg b s = 0 ∧ ∀ q : Fin W_meta, metaS b s q = false) ∧
                (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) (hs : s.1 + 1 < N_b b),
                  occ b ⟨s.1 + 1, hs⟩ = true →
                    occ b s = true ∧ proc b s < proc b ⟨s.1 + 1, hs⟩)) ∧
          -- (1b) Trivalent volume bound for `dyadicMetaDeliverFun`
          (let dyadicMetaDeliverFun : (Fin totIn → Bool) → K := fun x =>
            let charge (y : Fin P) : ℕ :=
              bitsToNat fun i : Fin B_c =>
                x ⟨y.1 * procW + i.1, by
                  have h1 : (y.1 + 1) * procW ≤ P * procW :=
                    Nat.mul_le_mul_right procW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procW] at h1 ⊢; omega⟩
            let metaP (y : Fin P) (q : Fin W_meta) : Bool :=
              x ⟨y.1 * procW + B_c + q.1, by
                have h1 : (y.1 + 1) * procW ≤ P * procW :=
                  Nat.mul_le_mul_right procW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, procW] at h1 ⊢; omega⟩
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
                have h1 := Finset.single_le_sum
                  (f := fun b' : Fin (L_dy + 1) => if ¬ (b'.1 < b.1) then N_b b' else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
                simpa using h1
              dsimp only [slotOff]; omega
            let occ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : Bool :=
              x ⟨P * procW + (slotOff b + s.1) * slotW, by
                have hlt := hOffLt b s
                have h1 : (slotOff b + s.1 + 1) * slotW ≤ totSlots * slotW :=
                  Nat.mul_le_mul_right slotW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotW] at h1 ⊢; omega⟩
            let proc (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : ℕ :=
              bitsToNat fun i : Fin B_p =>
                x ⟨P * procW + (slotOff b + s.1) * slotW + 1 + i.1, by
                  have hlt := hOffLt b s
                  have h1 : (slotOff b + s.1 + 1) * slotW ≤ totSlots * slotW :=
                    Nat.mul_le_mul_right slotW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotW] at h1 ⊢; omega⟩
            let chg (b : Fin (L_dy + 1)) (s : Fin (N_b b)) : ℕ :=
              bitsToNat fun i : Fin B_c =>
                x ⟨P * procW + (slotOff b + s.1) * slotW + 1 + B_p + i.1, by
                  have hlt := hOffLt b s
                  have h1 : (slotOff b + s.1 + 1) * slotW ≤ totSlots * slotW :=
                    Nat.mul_le_mul_right slotW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotW] at h1 ⊢; omega⟩
            let metaS (b : Fin (L_dy + 1)) (s : Fin (N_b b)) (q : Fin W_meta) : Bool :=
              x ⟨P * procW + (slotOff b + s.1) * slotW + 1 + B_p + B_c + q.1, by
                have hlt := hOffLt b s
                have h1 : (slotOff b + s.1 + 1) * slotW ≤ totSlots * slotW :=
                  Nat.mul_le_mul_right slotW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, slotW] at h1 ⊢; omega⟩
            if (∀ y : Fin P, charge y ≤ 2 ^ L_dy) ∧
               (∃ (b_y s_y : Fin P → ℕ),
                 (∀ y : Fin P, b_y y = (dyBucket (charge y)).1 ∧ s_y y < N_b (dyBucket (charge y))) ∧
                 (∀ y₁ y₂ : Fin P, b_y y₁ = b_y y₂ → s_y y₁ = s_y y₂ → y₁ = y₂) ∧
                 (∀ y : Fin P,
                   ∃ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                     occ b s = true ∧ b.1 = b_y y ∧ s.1 = s_y y ∧
                     proc b s = y.1 ∧ chg b s = charge y ∧ metaS b s = metaP y) ∧
                 (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                   occ b s = true →
                     ∃ y : Fin P, b_y y = b.1 ∧ s_y y = s.1 ∧
                       proc b s = y.1 ∧ chg b s = charge y ∧ metaS b s = metaP y) ∧
                 (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)),
                   occ b s = false →
                     proc b s = 0 ∧ chg b s = 0 ∧ ∀ q : Fin W_meta, metaS b s q = false) ∧
                 (∀ (b : Fin (L_dy + 1)) (s : Fin (N_b b)) (hs : s.1 + 1 < N_b b),
                   occ b ⟨s.1 + 1, hs⟩ = true →
                     occ b s = true ∧ proc b s < proc b ⟨s.1 + 1, hs⟩))
            then 1 else 0
          (netVol K dyadicMetaDeliverFun : ℝ) ≤
            (C_tr : ℝ) *
              (((2 ^ k_dy * (k_dy + 1) ^ 2 *
                  (B_c + B_p + (L_dy + 1) * (B_b + 1) + k_dy + 2) +
                (P + totSlots + 1) * (W_meta + B_b + B_p + B_c + 1) : ℕ) : ℝ) +
               C_rt * (M_md : ℝ) *
                 ((B_b + B_p + B_ck + w_chk + 1 : ℕ) : ℝ) * (h_md : ℝ) ^ ζ))) ∧
      -- =======================================================================
      -- PART 2: Global multi-slot wide-chunk stream transport
      -- =======================================================================
      (∀ (K : Type) [Field K] (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
        (∀ (N_src N_dst w : ℕ),
          let M : ℕ := max 1 (max N_src N_dst)
          let h_c : ℕ := max 1 (Nat.clog 2 M)
          h_c ^ a ≤ w + 1 →
          let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
            let act_out (i : Fin N_src) : Bool :=
              input ⟨i.1 * (w + 1), by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
              input ⟨i.1 * (w + 1) + 1 + b.1, by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let act_in (j : Fin N_dst) : Bool :=
              input ⟨(N_src + j.1) * (w + 1), by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
              input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            if ∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                ∀ i, pay_in (e i).1 = pay_out i.1 then 1 else 0
          (netVol K activeBijFun : ℝ) ≤
            C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
        ∀ (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
          (D_out D_in w_chk B_s_out B_s_in B_e B_pos : ℕ),
          1 ≤ w_chk →
          D_out ≤ 2 ^ B_s_out → D_in ≤ 2 ^ B_s_in →
          (∀ i : Fin S_src, cap_src i + w_chk + D_out < 2 ^ B_pos) →
          (∀ j : Fin S_dst, cap_dst j + w_chk + D_in < 2 ^ B_pos) →
          let K_out (i : Fin S_src) : ℕ := (cap_src i + w_chk - 1) / w_chk + D_out
          let K_in (j : Fin S_dst) : ℕ := (cap_dst j + w_chk - 1) / w_chk + D_in
          let N_src_chk : ℕ := ∑ i : Fin S_src, K_out i
          let N_dst_chk : ℕ := ∑ j : Fin S_dst, K_in j
          let M_st : ℕ := max 1 (max N_src_chk N_dst_chk)
          let h_st : ℕ := max 1 (Nat.clog 2 M_st)
          h_st ^ a ≤ B_e + 2 * B_pos + w_chk + 1 →
          let bitRecOutW : ℕ := 1 + B_s_out + B_pos + 1
          let bitRecInW : ℕ := 1 + B_s_in + B_pos + 1
          let srcSlotW (i : Fin S_src) : ℕ := D_out * (B_e + B_pos) + cap_src i * bitRecOutW
          let dstSlotW (j : Fin S_dst) : ℕ := D_in * (B_e + B_pos) + cap_dst j * bitRecInW
          let srcOff (i : Fin S_src) : ℕ :=
            ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), srcSlotW i'
          let dstOff (j : Fin S_dst) : ℕ :=
            ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), dstSlotW j'
          let totSrcW : ℕ := ∑ i : Fin S_src, srcSlotW i
          let totDstW : ℕ := ∑ j : Fin S_dst, dstSlotW j
          let totIn : ℕ := totSrcW + totDstW
          let k_src (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (D_out + cap_src i + K_out i * w_chk))
          let k_dst (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (D_in + cap_dst j + K_in j * w_chk))
          ∃ N : TensorNet K totIn,
            (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
            (∀ x : Fin totIn → Bool,
              let hSrcOff : ∀ i : Fin S_src, srcOff i + srcSlotW i ≤ totSrcW := fun i => by
                have hsplit : totSrcW =
                    (∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), srcSlotW i') +
                    (∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => ¬ (i'.1 < i.1)), srcSlotW i') := by
                  dsimp only [totSrcW]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                have hge : srcSlotW i ≤
                    ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => ¬ (i'.1 < i.1)), srcSlotW i' :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
                dsimp only [srcOff]; omega
              let hDstOff : ∀ j : Fin S_dst, dstOff j + dstSlotW j ≤ totDstW := fun j => by
                have hsplit : totDstW =
                    (∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), dstSlotW j') +
                    (∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => ¬ (j'.1 < j.1)), dstSlotW j') := by
                  dsimp only [totDstW]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                have hge : dstSlotW j ≤
                    ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => ¬ (j'.1 < j.1)), dstSlotW j' :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
                dsimp only [dstOff]; omega
              let edgeIdOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨srcOff i + d.1 * (B_e + B_pos) + b.1, by
                    have ho := hSrcOff i
                    have h1 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW] at ho ⊢; omega⟩
              let lenOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨srcOff i + d.1 * (B_e + B_pos) + B_e + b.1, by
                    have ho := hSrcOff i
                    have h1 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW] at ho ⊢; omega⟩
              let actBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
                x ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW, by
                  have ho := hSrcOff i
                  have h1 : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
              let strBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : ℕ :=
                bitsToNat fun b : Fin B_s_out =>
                  x ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + b.1, by
                    have ho := hSrcOff i
                    have h1 : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
              let offBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + b.1, by
                    have ho := hSrcOff i
                    have h1 : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
              let valBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
                x ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + B_pos, by
                  have ho := hSrcOff i
                  have h1 : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
              let edgeIdIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨totSrcW + dstOff j + d.1 * (B_e + B_pos) + b.1, by
                    have ho := hDstOff j
                    have h1 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW] at ho ⊢; omega⟩
              let lenIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totSrcW + dstOff j + d.1 * (B_e + B_pos) + B_e + b.1, by
                    have ho := hDstOff j
                    have h1 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW] at ho ⊢; omega⟩
              let actBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
                x ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW, by
                  have ho := hDstOff j
                  have h1 : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
              let strBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : ℕ :=
                bitsToNat fun b : Fin B_s_in =>
                  x ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1, by
                    have ho := hDstOff j
                    have h1 : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
              let offBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1, by
                    have ho := hDstOff j
                    have h1 : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
              let valBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
                x ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos, by
                  have ho := hDstOff j
                  have h1 : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
              let prefOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), lenOut i d'
              let totLenOut (i : Fin S_src) : ℕ := ∑ d : Fin D_out, lenOut i d
              let prefIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), lenIn j d'
              let totLenIn (j : Fin S_dst) : ℕ := ∑ d : Fin D_in, lenIn j d
              (∀ i₁ d₁ i₂ d₂, 0 < lenOut i₁ d₁ → 0 < lenOut i₂ d₂ →
                edgeIdOut i₁ d₁ = edgeIdOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) →
              N.eval x =
                if (∀ i : Fin S_src,
                      totLenOut i ≤ cap_src i ∧
                      ∀ pos : Fin (cap_src i),
                        if pos.1 < totLenOut i then
                          actBitOut i pos = true ∧
                          ∃ d : Fin D_out, prefOut i d ≤ pos.1 ∧ pos.1 < prefOut i d + lenOut i d ∧
                            strBitOut i pos = d.1 ∧ offBitOut i pos = pos.1 - prefOut i d
                        else
                          actBitOut i pos = false ∧ strBitOut i pos = 0 ∧
                          offBitOut i pos = 0 ∧ valBitOut i pos = false) ∧
                   (∀ j : Fin S_dst,
                      totLenIn j ≤ cap_dst j ∧
                      ∀ pos : Fin (cap_dst j),
                        if pos.1 < totLenIn j then
                          actBitIn j pos = true ∧
                          ∃ d : Fin D_in, prefIn j d ≤ pos.1 ∧ pos.1 < prefIn j d + lenIn j d ∧
                            strBitIn j pos = d.1 ∧ offBitIn j pos = pos.1 - prefIn j d
                        else
                          actBitIn j pos = false ∧ strBitIn j pos = 0 ∧
                          offBitIn j pos = 0 ∧ valBitIn j pos = false) ∧
                   (∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ →
                      edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
                   (∀ i d, 0 < lenOut i d →
                      ∃ j d', 0 < lenIn j d' ∧
                        edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d ∧
                        ∀ q : ℕ, q < lenOut i d →
                          ∃ (h1 : prefIn j d' + q < cap_dst j) (h2 : prefOut i d + q < cap_src i),
                            valBitIn j ⟨prefIn j d' + q, h1⟩ = valBitOut i ⟨prefOut i d + q, h2⟩) ∧
                   (∀ j d', 0 < lenIn j d' →
                      ∃ i d, 0 < lenOut i d ∧
                        edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d')
                then 1 else 0) ∧
            (N.size : ℝ) ≤
              (C_tr : ℝ) *
                (((∑ i : Fin S_src,
                    (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_e + B_pos + k_src i + 2) +
                     (D_out + K_out i + 1) * (B_pos + 1) ^ 2) +
                  ∑ j : Fin S_dst,
                    (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_e + B_pos + k_dst j + 2) +
                     (D_in + K_in j + 1) * (B_pos + 1) ^ 2) +
                  totIn + 1 : ℕ) : ℝ) +
                 C_rt * (M_st : ℝ) *
                   ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ)) ∧
      -- =======================================================================
      -- PART 3: Single-slot external-bit relay (`slotExtRelayFun`)
      -- =======================================================================
      (∀ (K : Type) [Field K] (D_in D_out T_cells T_buf B_c B_pos : ℕ),
        T_cells ≤ 2 ^ B_c → T_buf < 2 ^ B_pos →
        let R_in : ℕ := D_in * T_cells * 2
        let R_out : ℕ := D_out * T_cells
        let k_sr : ℕ := max 1 (Nat.clog 2 (R_in + R_out + 2 * T_buf))
        let totW : ℕ := (R_in + R_out) * B_pos + 4 * T_buf
        let slotExtRelayFun : (Fin totW → Bool) → K := fun x =>
          let inRunLen (r : Fin R_in) : ℕ :=
            bitsToNat fun b : Fin B_pos =>
              x ⟨r.1 * B_pos + b.1, by
                have h1 : (r.1 + 1) * B_pos ≤ R_in * B_pos :=
                  Nat.mul_le_mul_right B_pos (by omega)
                rw [Nat.add_mul, one_mul] at h1
                have h2 : R_in * B_pos ≤ (R_in + R_out) * B_pos :=
                  Nat.mul_le_mul_right B_pos (by omega)
                dsimp only [totW] at h1 h2 ⊢; omega⟩
          let inKeep (d : Fin D_in) (c : Fin T_cells) : ℕ :=
            inRunLen ⟨(d.1 * T_cells + c.1) * 2, by
              have h1 : d.1 * T_cells + c.1 + 1 ≤ D_in * T_cells := by
                have := Nat.mul_le_mul_right T_cells (by omega : d.1 + 1 ≤ D_in)
                rw [Nat.add_mul, one_mul] at this; omega
              dsimp only [R_in]; omega⟩
          let outRunLen (r : Fin R_out) : ℕ :=
            bitsToNat fun b : Fin B_pos =>
              x ⟨(R_in + r.1) * B_pos + b.1, by
                have h1 : (R_in + r.1 + 1) * B_pos ≤ (R_in + R_out) * B_pos :=
                  Nat.mul_le_mul_right B_pos (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW] at h1 ⊢; omega⟩
          let outLen (d : Fin D_out) (c : Fin T_cells) : ℕ :=
            outRunLen ⟨d.1 * T_cells + c.1, by
              have := Nat.mul_le_mul_right T_cells (by omega : d.1 + 1 ≤ D_out)
              rw [Nat.add_mul, one_mul] at this; dsimp only [R_out]; omega⟩
          let actBitIn (pos : Fin T_buf) : Bool :=
            x ⟨(R_in + R_out) * B_pos + pos.1 * 2, by dsimp only [totW]; omega⟩
          let valBitIn (pos : Fin T_buf) : Bool :=
            x ⟨(R_in + R_out) * B_pos + pos.1 * 2 + 1, by dsimp only [totW]; omega⟩
          let actBitOut (pos : Fin T_buf) : Bool :=
            x ⟨(R_in + R_out) * B_pos + 2 * T_buf + pos.1 * 2, by dsimp only [totW]; omega⟩
          let valBitOut (pos : Fin T_buf) : Bool :=
            x ⟨(R_in + R_out) * B_pos + 2 * T_buf + pos.1 * 2 + 1, by dsimp only [totW]; omega⟩
          let prefInKeep (d : Fin D_in) (c : Fin T_cells) : ℕ :=
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < (d.1 * T_cells + c.1) * 2),
              inRunLen r'
          let totIn : ℕ := ∑ r : Fin R_in, inRunLen r
          let prefOut (d : Fin D_out) (c : Fin T_cells) : ℕ :=
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < d.1 * T_cells + c.1),
              outRunLen r'
          let totOut : ℕ := ∑ r : Fin R_out, outRunLen r
          if totIn ≤ T_buf ∧ totOut ≤ T_buf ∧
             (∀ pos : Fin T_buf, actBitIn pos = decide (pos.1 < totIn)) ∧
             (∀ pos : Fin T_buf, actBitOut pos = decide (pos.1 < totOut)) ∧
             (∀ d₁ d₂ : Fin D_in, ∀ c : Fin T_cells,
                0 < inKeep d₁ c → 0 < inKeep d₂ c → d₁ = d₂) ∧
             (∀ d₁ d₂ : Fin D_out, ∀ c : Fin T_cells,
                0 < outLen d₁ c → 0 < outLen d₂ c → d₁ = d₂) ∧
             (∀ (d_in : Fin D_in) (c : Fin T_cells), 0 < inKeep d_in c →
                ∃ d_out : Fin D_out, outLen d_out c = inKeep d_in c ∧
                  ∀ q : ℕ, q < inKeep d_in c →
                    ∃ (h1 : prefOut d_out c + q < T_buf) (h2 : prefInKeep d_in c + q < T_buf),
                      valBitOut ⟨prefOut d_out c + q, h1⟩ =
                        valBitIn ⟨prefInKeep d_in c + q, h2⟩) ∧
             (∀ (d_out : Fin D_out) (c : Fin T_cells), 0 < outLen d_out c →
                ∃ d_in : Fin D_in, inKeep d_in c = outLen d_out c)
          then 1 else 0
        netVol K slotExtRelayFun ≤
          C_tr * 2 ^ k_sr * (k_sr + 1) ^ 2 * (B_c + B_pos + k_sr + 2)) := by
  sorry

end SimpleOmega94
