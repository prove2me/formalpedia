-- Prove2me | Theorems.hex_75.hex_f8.Thm_SimpleOmega94_compression_step2_sharp_ext
-- name    : SimpleOmega94.compression_step2_sharp_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T03:44:56.024744+00:00
-- url     : https://prove2.me/theorems/75f8d8b3-2112-5387-987f-20dff8341d9b
-- title:
--   Sharp Step-2 External-Bit Forwarding: Single-Stage and Multi-Stage Chain
-- statement:
--   There exists a universal constant $C_{\mathrm{es}} \ge 1$ such that over every field $K$, for any routing parameters $a \ge 2$, $C_{\mathrm{rt}} > 0$, $\zeta > 0$ obeying the wide-payload active bijection bound $\mathrm{vol}_K(\mathrm{activeBijFun}_{N_{\mathrm{src}}, N_{\mathrm{dst}}, w}) \le C_{\mathrm{rt}} M (w + 1) h_c^\zeta$ whenever $h_c^a \le w + 1$ (with $M = \max(1, N_{\mathrm{src}}, N_{\mathrm{dst}})$ and $h_c = \max(1, \lceil \log_2 M \rceil)$), the following sharp external-bit forwarding constructions hold:
--
--   1. **Sharp single-stage dyadic external-bit forwarding:** Let $S_{\mathrm{src}}, S_{\mathrm{dst}} \in \mathbb{N}$ be slot counts with capacities $\mathrm{cap}_{\mathrm{src}}(i), \mathrm{cap}_{\mathrm{dst}}(j)$, run counts $R_{\mathrm{out}}, R_{\mathrm{in}}$, local channel counts $D_{\mathrm{out}}, D_{\mathrm{in}}$, chunk width $w_{\mathrm{chk}} \ge 1$, and bit-widths $B_{s,\mathrm{out}}, B_{s,\mathrm{in}}, B_e, B_{\mathrm{pos}}$ satisfying $D_{\mathrm{out}} \le 2^{B_{s,\mathrm{out}}}$, $D_{\mathrm{in}} \le 2^{B_{s,\mathrm{in}}}$, $\mathrm{cap}_{\mathrm{src}}(i) + w_{\mathrm{chk}} + D_{\mathrm{out}} < 2^{B_{\mathrm{pos}}}$, $\mathrm{cap}_{\mathrm{dst}}(j) + w_{\mathrm{chk}} + D_{\mathrm{in}} < 2^{B_{\mathrm{pos}}}$, and the wide-chunk condition $h_{\mathrm{st}}^a \le B_e + 2 B_{\mathrm{pos}} + w_{\mathrm{chk}} + 1$ (where $K_{\mathrm{out}}(i) = \lfloor (\mathrm{cap}_{\mathrm{src}}(i) + w_{\mathrm{chk}} - 1)/w_{\mathrm{chk}} \rfloor + D_{\mathrm{out}}$, $K_{\mathrm{in}}(j) = \lfloor (\mathrm{cap}_{\mathrm{dst}}(j) + w_{\mathrm{chk}} - 1)/w_{\mathrm{chk}} \rfloor + D_{\mathrm{in}}$, $M_{\mathrm{st}} = \max(1, \sum_i K_{\mathrm{out}}(i), \sum_j K_{\mathrm{in}}(j))$, and $h_{\mathrm{st}} = \max(1, \lceil \log_2 M_{\mathrm{st}} \rceil)$). Define the bit-level, chunk-level, and run-routing Batcher exponents
--      $$k_{\mathrm{src}}(i) = \max\bigl(1, \lceil \log_2(D_{\mathrm{out}} + \mathrm{cap}_{\mathrm{src}}(i) + K_{\mathrm{out}}(i) w_{\mathrm{chk}}) \rceil\bigr), \quad k_{\mathrm{chk},\mathrm{out}}(i) = \max\bigl(1, \lceil \log_2(D_{\mathrm{out}} + K_{\mathrm{out}}(i)) \rceil\bigr),$$
--      $$k_{\mathrm{dst}}(j) = \max\bigl(1, \lceil \log_2(D_{\mathrm{in}} + \mathrm{cap}_{\mathrm{dst}}(j) + K_{\mathrm{in}}(j) w_{\mathrm{chk}}) \rceil\bigr), \quad k_{\mathrm{chk},\mathrm{in}}(j) = \max\bigl(1, \lceil \log_2(D_{\mathrm{in}} + K_{\mathrm{in}}(j)) \rceil\bigr),$$
--      $$k_{\mathrm{rr},\mathrm{src}}(i) = \max\bigl(1, \lceil \log_2(R_{\mathrm{out}} + 2\,\mathrm{cap}_{\mathrm{src}}(i)) \rceil\bigr), \qquad k_{\mathrm{rr},\mathrm{dst}}(j) = \max\bigl(1, \lceil \log_2(R_{\mathrm{in}} + 2\,\mathrm{cap}_{\mathrm{dst}}(j)) \rceil\bigr).$$
--      Then there exists a trivalent tensor network $N$ on the concatenated source-buffer, routing-plan, and destination-buffer boundary of width $\mathrm{totIn}$ such that on every valid plan, every source value assignment determines a unique matching destination value assignment, $N(x) \in \{0, 1\}$ is the exact indicator of active-mask and stage-matching validity, and
--      $$\mathrm{size}(N) \le C_{\mathrm{es}} \Biggl(\sum_i \Bigl(2^{k_{\mathrm{src}}(i)}(k_{\mathrm{src}}(i)+1)^2(B_{s,\mathrm{out}} + B_{\mathrm{pos}} + k_{\mathrm{src}}(i) + 2) + 2^{k_{\mathrm{chk},\mathrm{out}}(i)}(k_{\mathrm{chk},\mathrm{out}}(i)+1)^2(B_e + B_{\mathrm{pos}} + k_{\mathrm{chk},\mathrm{out}}(i) + 2)$$
--      $$\quad + (D_{\mathrm{out}} + K_{\mathrm{out}}(i) + 1)(B_{\mathrm{pos}}+1)^2 + 2^{k_{\mathrm{rr},\mathrm{src}}(i)}(k_{\mathrm{rr},\mathrm{src}}(i)+1)^2(B_{\mathrm{pos}} + k_{\mathrm{rr},\mathrm{src}}(i) + 2)\Bigr)$$
--      $$\quad + \sum_j \Bigl(2^{k_{\mathrm{dst}}(j)}(k_{\mathrm{dst}}(j)+1)^2(B_{s,\mathrm{in}} + B_{\mathrm{pos}} + k_{\mathrm{dst}}(j) + 2) + 2^{k_{\mathrm{chk},\mathrm{in}}(j)}(k_{\mathrm{chk},\mathrm{in}}(j)+1)^2(B_e + B_{\mathrm{pos}} + k_{\mathrm{chk},\mathrm{in}}(j) + 2)$$
--      $$\quad + (D_{\mathrm{in}} + K_{\mathrm{in}}(j) + 1)(B_{\mathrm{pos}}+1)^2 + 2^{k_{\mathrm{rr},\mathrm{dst}}(j)}(k_{\mathrm{rr},\mathrm{dst}}(j)+1)^2(B_{\mathrm{pos}} + k_{\mathrm{rr},\mathrm{dst}}(j) + 2)\Bigr) + \mathrm{totIn} + 1$$
--      $$\quad + C_{\mathrm{rt}} M_{\mathrm{st}} (B_e + 2 B_{\mathrm{pos}} + w_{\mathrm{chk}} + 1) h_{\mathrm{st}}^\zeta \Biggr).$$
--
--   2. **Sharp multi-stage external-bit forwarding chain:** For any $L \ge 1$ consecutive stages with slot counts $S_{\mathrm{st}}(0), \dots, S_{\mathrm{st}}(L)$ and capacities $\mathrm{cap}_{\mathrm{st}}(s, i)$ each satisfying the above per-stage hypotheses, there exists a trivalent tensor network $N_{\mathrm{chain}}$ on the initial buffer, concatenated stage plans, and final buffer such that whenever every stage plan is valid and consecutive stage totals agree ($\mathrm{totDst}_s(j) = \mathrm{totSrc}_{s+1}(j)$), any initial value assignment $v_0$ determines a unique chain of intermediate buffer values, $N_{\mathrm{chain}}(x) \in \{0, 1\}$ is the exact indicator of initial/final active-mask validity and end-to-end value forwarding across all $L$ stages, and $\mathrm{size}(N_{\mathrm{chain}})$ is bounded by $C_{\mathrm{es}}$ times the sum over $s \in \{0, \dots, L-1\}$ of the sharp single-stage bounds above.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Sharp Step-2 External-Bit Forwarding Stage & Multi-Stage Chain (`compression_step2_sharp_ext`):**
Sharp companion to `compression_step2_ext_stage` Parts (2)--(3) using `compression_step2_sharp_transport`
so that edge-ID width `B_e` only multiplies `2 ^ k_chk_out` / `2 ^ k_chk_in` (chunk counts) rather than
`2 ^ k_src` / `2 ^ k_dst` (bit counts). -/
theorem compression_step2_sharp_ext :
    ∃ C_es : ℕ, 1 ≤ C_es ∧
      -- =======================================================================
      -- PART 2: Single-stage dyadic external-bit forwarding (`extForwardStageNet`)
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
            @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
          (netVol K activeBijFun : ℝ) ≤
            C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
        ∀ (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
          (R_out R_in D_out D_in w_chk B_s_out B_s_in B_e B_pos : ℕ),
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
          let bufSrcOff (i : Fin S_src) : ℕ :=
            ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), 2 * cap_src i'
          let totBufSrc : ℕ := ∑ i : Fin S_src, 2 * cap_src i
          let srcPlanW : ℕ := R_out * (2 * B_pos) + D_out * (B_e + B_pos)
          let totPlanSrc : ℕ := S_src * srcPlanW
          let dstPlanW : ℕ := D_in * (B_e + B_pos) + R_in * (2 * B_pos)
          let totPlanDst : ℕ := S_dst * dstPlanW
          let bufDstOff (j : Fin S_dst) : ℕ :=
            ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), 2 * cap_dst j'
          let totBufDst : ℕ := ∑ j : Fin S_dst, 2 * cap_dst j
          let totIn : ℕ := totBufSrc + totPlanSrc + totPlanDst + totBufDst
          let k_src (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (D_out + cap_src i + K_out i * w_chk))
          let k_dst (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (D_in + cap_dst j + K_in j * w_chk))
          let k_chk_out (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (D_out + K_out i))
          let k_chk_in (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (D_in + K_in j))
          let k_rr_src (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (R_out + 2 * cap_src i))
          let k_rr_dst (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (R_in + 2 * cap_dst j))
          ∃ N : TensorNet K totIn,
            (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
            (∀ x : Fin totIn → Bool,
              let hBufSrcOff : ∀ i : Fin S_src, bufSrcOff i + 2 * cap_src i ≤ totBufSrc := fun i => by
                have hsplit : totBufSrc =
                    (∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), 2 * cap_src i') +
                    (∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => ¬ (i'.1 < i.1)), 2 * cap_src i') := by
                  dsimp only [totBufSrc]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                have hge : 2 * cap_src i ≤
                    ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => ¬ (i'.1 < i.1)), 2 * cap_src i' :=
                  Finset.single_le_sum (f := fun i' : Fin S_src => 2 * cap_src i')
                    (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.lt_irrefl _⟩)
                dsimp only [bufSrcOff]; omega
              let hBufDstOff : ∀ j : Fin S_dst, bufDstOff j + 2 * cap_dst j ≤ totBufDst := fun j => by
                have hsplit : totBufDst =
                    (∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), 2 * cap_dst j') +
                    (∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => ¬ (j'.1 < j.1)), 2 * cap_dst j') := by
                  dsimp only [totBufDst]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                have hge : 2 * cap_dst j ≤
                    ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => ¬ (j'.1 < j.1)), 2 * cap_dst j' :=
                  Finset.single_le_sum (f := fun j' : Fin S_dst => 2 * cap_dst j')
                    (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.lt_irrefl _⟩)
                dsimp only [bufDstOff]; omega
              let actBufSrc (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
                x ⟨bufSrcOff i + pos.1 * 2, by have := hBufSrcOff i; dsimp only [totIn]; omega⟩
              let valBufSrc (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
                x ⟨bufSrcOff i + pos.1 * 2 + 1, by have := hBufSrcOff i; dsimp only [totIn]; omega⟩
              let srcRunLen (i : Fin S_src) (r : Fin R_out) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + i.1 * srcPlanW + r.1 * (2 * B_pos) + b.1, by
                    have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_out * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
              let srcRunDstOff (i : Fin S_src) (r : Fin R_out) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + i.1 * srcPlanW + r.1 * (2 * B_pos) + B_pos + b.1, by
                    have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_out * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
              let edgeIdOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + b.1, by
                    have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
              let lenOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + B_e + b.1, by
                    have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
              let edgeIdIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + b.1, by
                    have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
              let lenIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + B_e + b.1, by
                    have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
              let dstRunLen (j : Fin S_dst) (r : Fin R_in) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + D_in * (B_e + B_pos) + r.1 * (2 * B_pos) + b.1, by
                    have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_in * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
              let dstRunOutOff (j : Fin S_dst) (r : Fin R_in) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + D_in * (B_e + B_pos) + r.1 * (2 * B_pos) + B_pos + b.1, by
                    have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_in * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
              let actBufDst (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
                x ⟨totBufSrc + totPlanSrc + totPlanDst + bufDstOff j + pos.1 * 2, by
                  have := hBufDstOff j; dsimp only [totIn]; omega⟩
              let valBufDst (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
                x ⟨totBufSrc + totPlanSrc + totPlanDst + bufDstOff j + pos.1 * 2 + 1, by
                  have := hBufDstOff j; dsimp only [totIn]; omega⟩
              let prefSrc (i : Fin S_src) (r : Fin R_out) : ℕ :=
                ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), srcRunLen i r'
              let totSrc (i : Fin S_src) : ℕ := ∑ r : Fin R_out, srcRunLen i r
              let prefOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), lenOut i d'
              let totLenOut (i : Fin S_src) : ℕ := ∑ d : Fin D_out, lenOut i d
              let prefIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), lenIn j d'
              let totLenIn (j : Fin S_dst) : ℕ := ∑ d : Fin D_in, lenIn j d
              let prefDst (j : Fin S_dst) (r : Fin R_in) : ℕ :=
                ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), dstRunLen j r'
              let totDst (j : Fin S_dst) : ℕ := ∑ r : Fin R_in, dstRunLen j r
              let validPlan : Prop :=
                (∀ i₁ d₁ i₂ d₂, 0 < lenOut i₁ d₁ → 0 < lenOut i₂ d₂ →
                  edgeIdOut i₁ d₁ = edgeIdOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) ∧
                (∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ →
                  edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
                (∀ i : Fin S_src,
                  totSrc i = totLenOut i ∧ totLenOut i ≤ cap_src i ∧
                  (∀ (r : Fin R_out) (q : ℕ), q < srcRunLen i r → srcRunDstOff i r + q < totLenOut i) ∧
                  (∀ (r₁ r₂ : Fin R_out) (q₁ q₂ : ℕ), q₁ < srcRunLen i r₁ → q₂ < srcRunLen i r₂ →
                    srcRunDstOff i r₁ + q₁ = srcRunDstOff i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) ∧
                (∀ i d, 0 < lenOut i d →
                  ∃ j d', 0 < lenIn j d' ∧ edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d) ∧
                (∀ j d', 0 < lenIn j d' →
                  ∃ i d, 0 < lenOut i d ∧ edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d') ∧
                (∀ j : Fin S_dst,
                  totDst j = totLenIn j ∧ totLenIn j ≤ cap_dst j ∧
                  (∀ (r : Fin R_in) (q : ℕ), q < dstRunLen j r → dstRunOutOff j r + q < totLenIn j) ∧
                  (∀ (r₁ r₂ : Fin R_in) (q₁ q₂ : ℕ), q₁ < dstRunLen j r₁ → q₂ < dstRunLen j r₂ →
                    dstRunOutOff j r₁ + q₁ = dstRunOutOff j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))
              let valMatchesStage
                  (vSrc : ∀ i : Fin S_src, Fin (cap_src i) → Bool)
                  (vDst : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool) : Prop :=
                (∀ (j : Fin S_dst) (pos : Fin (cap_dst j)), ¬ (pos.1 < totDst j) → vDst j pos = false) ∧
                (∀ (i : Fin S_src) (r_s : Fin R_out) (q_s : ℕ), q_s < srcRunLen i r_s →
                  ∀ (d : Fin D_out), prefOut i d ≤ srcRunDstOff i r_s + q_s →
                    srcRunDstOff i r_s + q_s < prefOut i d + lenOut i d →
                  ∀ (j : Fin S_dst) (d' : Fin D_in), 0 < lenIn j d' → edgeIdIn j d' = edgeIdOut i d →
                  ∀ (r_d : Fin R_in) (q_d : ℕ), q_d < dstRunLen j r_d →
                    prefDst j r_d + q_d = prefIn j d' + (srcRunDstOff i r_s + q_s - prefOut i d) →
                  ∃ (h1 : dstRunOutOff j r_d + q_d < cap_dst j) (h2 : prefSrc i r_s + q_s < cap_src i),
                    vDst j ⟨dstRunOutOff j r_d + q_d, h1⟩ = vSrc i ⟨prefSrc i r_s + q_s, h2⟩)
              validPlan →
              (∀ vSrc : ∀ i : Fin S_src, Fin (cap_src i) → Bool,
                ∃! vDst : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool,
                  valMatchesStage vSrc vDst) ∧
              N.eval x =
                if (∀ i pos, actBufSrc i pos = decide (pos.1 < totSrc i)) ∧
                   (∀ j pos, actBufDst j pos = decide (pos.1 < totDst j)) ∧
                   valMatchesStage valBufSrc valBufDst
                then 1 else 0) ∧
            (N.size : ℝ) ≤
              (C_es : ℝ) *
                (((∑ i : Fin S_src,
                    (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
                     2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
                     (D_out + K_out i + 1) * (B_pos + 1) ^ 2 +
                     2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2)) +
                  ∑ j : Fin S_dst,
                    (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
                     2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
                     (D_in + K_in j + 1) * (B_pos + 1) ^ 2 +
                     2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2)) +
                  totIn + 1 : ℕ) : ℝ) +
                 C_rt * (M_st : ℝ) *
                   ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ)) ∧
      -- =======================================================================
      -- PART 3: Multi-stage external-bit forwarding chain (`extForwardChainNet`)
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
            @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
          (netVol K activeBijFun : ℝ) ≤
            C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
        ∀ (L : ℕ) (hL : 1 ≤ L),
          ∀ (S_st : Fin (L + 1) → ℕ)
            (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
            (R_out R_in D_out D_in w_chk B_s_out B_s_in B_e B_pos : Fin L → ℕ),
            (∀ s : Fin L, 1 ≤ w_chk s) →
            (∀ s : Fin L, D_out s ≤ 2 ^ B_s_out s) →
            (∀ s : Fin L, D_in s ≤ 2 ^ B_s_in s) →
            (∀ (s : Fin L) (i : Fin (S_st s.castSucc)),
              cap_st s.castSucc i + w_chk s + D_out s < 2 ^ B_pos s) →
            (∀ (s : Fin L) (j : Fin (S_st s.succ)),
              cap_st s.succ j + w_chk s + D_in s < 2 ^ B_pos s) →
            let K_out (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
              (cap_st s.castSucc i + w_chk s - 1) / w_chk s + D_out s
            let K_in (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
              (cap_st s.succ j + w_chk s - 1) / w_chk s + D_in s
            let N_src_chk (s : Fin L) : ℕ := ∑ i : Fin (S_st s.castSucc), K_out s i
            let N_dst_chk (s : Fin L) : ℕ := ∑ j : Fin (S_st s.succ), K_in s j
            let M_st (s : Fin L) : ℕ := max 1 (max (N_src_chk s) (N_dst_chk s))
            let h_st (s : Fin L) : ℕ := max 1 (Nat.clog 2 (M_st s))
            (∀ s : Fin L, (h_st s) ^ a ≤ B_e s + 2 * B_pos s + w_chk s + 1) →
            let totBuf (s : Fin (L + 1)) : ℕ := ∑ i : Fin (S_st s), 2 * cap_st s i
            let bufOff (s : Fin (L + 1)) (i : Fin (S_st s)) : ℕ :=
              ∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => i'.1 < i.1), 2 * cap_st s i'
            let srcPlanW (s : Fin L) : ℕ := R_out s * (2 * B_pos s) + D_out s * (B_e s + B_pos s)
            let dstPlanW (s : Fin L) : ℕ := D_in s * (B_e s + B_pos s) + R_in s * (2 * B_pos s)
            let totPlanSrc (s : Fin L) : ℕ := S_st s.castSucc * srcPlanW s
            let totPlanDst (s : Fin L) : ℕ := S_st s.succ * dstPlanW s
            let stagePlanW (s : Fin L) : ℕ := totPlanSrc s + totPlanDst s
            let planOff (s : Fin L) : ℕ :=
              ∑ s' ∈ Finset.univ.filter (fun s' : Fin L => s'.1 < s.1), stagePlanW s'
            let totPlans : ℕ := ∑ s : Fin L, stagePlanW s
            let totChainIn : ℕ := totBuf 0 + totPlans + totBuf (Fin.last L)
            let k_src (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
              max 1 (Nat.clog 2 (D_out s + cap_st s.castSucc i + K_out s i * w_chk s))
            let k_dst (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
              max 1 (Nat.clog 2 (D_in s + cap_st s.succ j + K_in s j * w_chk s))
            let k_chk_out (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
              max 1 (Nat.clog 2 (D_out s + K_out s i))
            let k_chk_in (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
              max 1 (Nat.clog 2 (D_in s + K_in s j))
            let k_rr_src (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
              max 1 (Nat.clog 2 (R_out s + 2 * cap_st s.castSucc i))
            let k_rr_dst (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
              max 1 (Nat.clog 2 (R_in s + 2 * cap_st s.succ j))
            let stageInW (s : Fin L) : ℕ :=
              totBuf s.castSucc + totPlanSrc s + totPlanDst s + totBuf s.succ
            ∃ N_chain : TensorNet K totChainIn,
              (∀ v : Fin N_chain.numVerts, N_chain.deg v ≤ 3) ∧
              (∀ x : Fin totChainIn → Bool,
                let hBufOff : ∀ (s : Fin (L + 1)) (i : Fin (S_st s)),
                    bufOff s i + 2 * cap_st s i ≤ totBuf s := fun s i => by
                  have hsplit : totBuf s =
                      (∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => i'.1 < i.1), 2 * cap_st s i') +
                      (∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => ¬ (i'.1 < i.1)), 2 * cap_st s i') := by
                    dsimp only [totBuf]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                  have hge : 2 * cap_st s i ≤
                      ∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => ¬ (i'.1 < i.1)), 2 * cap_st s i' :=
                    Finset.single_le_sum (f := fun i' : Fin (S_st s) => 2 * cap_st s i')
                      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.lt_irrefl _⟩)
                  dsimp only [bufOff]; omega
                let hPlanOff : ∀ s : Fin L, planOff s + stagePlanW s ≤ totPlans := fun s => by
                  have hsplit : totPlans =
                      (∑ s' ∈ Finset.univ.filter (fun s' : Fin L => s'.1 < s.1), stagePlanW s') +
                      (∑ s' ∈ Finset.univ.filter (fun s' : Fin L => ¬ (s'.1 < s.1)), stagePlanW s') := by
                    dsimp only [totPlans]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                  have hge : stagePlanW s ≤
                      ∑ s' ∈ Finset.univ.filter (fun s' : Fin L => ¬ (s'.1 < s.1)), stagePlanW s' :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, Nat.lt_irrefl _⟩)
                  dsimp only [planOff]; omega
                let actBuf0 (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)) : Bool :=
                  x ⟨bufOff 0 i + pos.1 * 2, by have := hBufOff 0 i; dsimp only [totChainIn]; omega⟩
                let valBuf0 (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)) : Bool :=
                  x ⟨bufOff 0 i + pos.1 * 2 + 1, by have := hBufOff 0 i; dsimp only [totChainIn]; omega⟩
                let srcRunLen (s : Fin L) (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + r.1 * (2 * B_pos s) + b.1, by
                      have hp := hPlanOff s
                      have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_out s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
                let srcRunDstOff (s : Fin L) (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + r.1 * (2 * B_pos s) + B_pos s + b.1, by
                      have hp := hPlanOff s
                      have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_out s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
                let edgeIdOut (s : Fin L) (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) : ℕ :=
                  bitsToNat fun b : Fin (B_e s) =>
                    x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + R_out s * (2 * B_pos s) + d.1 * (B_e s + B_pos s) + b.1, by
                      have hp := hPlanOff s
                      have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_out s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
                let lenOut (s : Fin L) (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + R_out s * (2 * B_pos s) + d.1 * (B_e s + B_pos s) + B_e s + b.1, by
                      have hp := hPlanOff s
                      have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_out s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
                let edgeIdIn (s : Fin L) (j : Fin (S_st s.succ)) (d : Fin (D_in s)) : ℕ :=
                  bitsToNat fun b : Fin (B_e s) =>
                    x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + d.1 * (B_e s + B_pos s) + b.1, by
                      have hp := hPlanOff s
                      have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_in s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
                let lenIn (s : Fin L) (j : Fin (S_st s.succ)) (d : Fin (D_in s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + d.1 * (B_e s + B_pos s) + B_e s + b.1, by
                      have hp := hPlanOff s
                      have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_in s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
                let dstRunLen (s : Fin L) (j : Fin (S_st s.succ)) (r : Fin (R_in s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + D_in s * (B_e s + B_pos s) + r.1 * (2 * B_pos s) + b.1, by
                      have hp := hPlanOff s
                      have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_in s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
                let dstRunOutOff (s : Fin L) (j : Fin (S_st s.succ)) (r : Fin (R_in s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + D_in s * (B_e s + B_pos s) + r.1 * (2 * B_pos s) + B_pos s + b.1, by
                      have hp := hPlanOff s
                      have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_in s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
                let actBufL (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)) : Bool :=
                  x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) j + pos.1 * 2, by
                    have := hBufOff (Fin.last L) j; dsimp only [totChainIn]; omega⟩
                let valBufL (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)) : Bool :=
                  x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) j + pos.1 * 2 + 1, by
                    have := hBufOff (Fin.last L) j; dsimp only [totChainIn]; omega⟩
                let prefSrc (s : Fin L) (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) : ℕ :=
                  ∑ r' ∈ Finset.univ.filter (fun r' : Fin (R_out s) => r'.1 < r.1), srcRunLen s i r'
                let totSrc (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
                  ∑ r : Fin (R_out s), srcRunLen s i r
                let prefOut (s : Fin L) (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) : ℕ :=
                  ∑ d' ∈ Finset.univ.filter (fun d' : Fin (D_out s) => d'.1 < d.1), lenOut s i d'
                let totLenOut (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
                  ∑ d : Fin (D_out s), lenOut s i d
                let prefIn (s : Fin L) (j : Fin (S_st s.succ)) (d : Fin (D_in s)) : ℕ :=
                  ∑ d' ∈ Finset.univ.filter (fun d' : Fin (D_in s) => d'.1 < d.1), lenIn s j d'
                let totLenIn (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
                  ∑ d : Fin (D_in s), lenIn s j d
                let prefDst (s : Fin L) (j : Fin (S_st s.succ)) (r : Fin (R_in s)) : ℕ :=
                  ∑ r' ∈ Finset.univ.filter (fun r' : Fin (R_in s) => r'.1 < r.1), dstRunLen s j r'
                let totDst (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
                  ∑ r : Fin (R_in s), dstRunLen s j r
                let validStage (s : Fin L) : Prop :=
                  (∀ i₁ d₁ i₂ d₂, 0 < lenOut s i₁ d₁ → 0 < lenOut s i₂ d₂ →
                    edgeIdOut s i₁ d₁ = edgeIdOut s i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) ∧
                  (∀ j₁ d₁ j₂ d₂, 0 < lenIn s j₁ d₁ → 0 < lenIn s j₂ d₂ →
                    edgeIdIn s j₁ d₁ = edgeIdIn s j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
                  (∀ i : Fin (S_st s.castSucc),
                    totSrc s i = totLenOut s i ∧ totLenOut s i ≤ cap_st s.castSucc i ∧
                    (∀ (r : Fin (R_out s)) (q : ℕ), q < srcRunLen s i r →
                      srcRunDstOff s i r + q < totLenOut s i) ∧
                    (∀ (r₁ r₂ : Fin (R_out s)) (q₁ q₂ : ℕ),
                      q₁ < srcRunLen s i r₁ → q₂ < srcRunLen s i r₂ →
                      srcRunDstOff s i r₁ + q₁ = srcRunDstOff s i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) ∧
                  (∀ i d, 0 < lenOut s i d →
                    ∃ j d', 0 < lenIn s j d' ∧
                      edgeIdIn s j d' = edgeIdOut s i d ∧ lenIn s j d' = lenOut s i d) ∧
                  (∀ j d', 0 < lenIn s j d' →
                    ∃ i d, 0 < lenOut s i d ∧
                      edgeIdOut s i d = edgeIdIn s j d' ∧ lenOut s i d = lenIn s j d') ∧
                  (∀ j : Fin (S_st s.succ),
                    totDst s j = totLenIn s j ∧ totLenIn s j ≤ cap_st s.succ j ∧
                    (∀ (r : Fin (R_in s)) (q : ℕ), q < dstRunLen s j r →
                      dstRunOutOff s j r + q < totLenIn s j) ∧
                    (∀ (r₁ r₂ : Fin (R_in s)) (q₁ q₂ : ℕ),
                      q₁ < dstRunLen s j r₁ → q₂ < dstRunLen s j r₂ →
                      dstRunOutOff s j r₁ + q₁ = dstRunOutOff s j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))
                let valMatchesStage (s : Fin L)
                    (vSrc : ∀ i : Fin (S_st s.castSucc), Fin (cap_st s.castSucc i) → Bool)
                    (vDst : ∀ j : Fin (S_st s.succ), Fin (cap_st s.succ j) → Bool) : Prop :=
                  (∀ (j : Fin (S_st s.succ)) (pos : Fin (cap_st s.succ j)),
                    ¬ (pos.1 < totDst s j) → vDst j pos = false) ∧
                  (∀ (i : Fin (S_st s.castSucc)) (r_s : Fin (R_out s)) (q_s : ℕ),
                    q_s < srcRunLen s i r_s →
                    ∀ (d : Fin (D_out s)), prefOut s i d ≤ srcRunDstOff s i r_s + q_s →
                      srcRunDstOff s i r_s + q_s < prefOut s i d + lenOut s i d →
                    ∀ (j : Fin (S_st s.succ)) (d' : Fin (D_in s)),
                      0 < lenIn s j d' → edgeIdIn s j d' = edgeIdOut s i d →
                    ∀ (r_d : Fin (R_in s)) (q_d : ℕ), q_d < dstRunLen s j r_d →
                      prefDst s j r_d + q_d =
                        prefIn s j d' + (srcRunDstOff s i r_s + q_s - prefOut s i d) →
                    ∃ (h1 : dstRunOutOff s j r_d + q_d < cap_st s.succ j)
                      (h2 : prefSrc s i r_s + q_s < cap_st s.castSucc i),
                      vDst j ⟨dstRunOutOff s j r_d + q_d, h1⟩ =
                        vSrc i ⟨prefSrc s i r_s + q_s, h2⟩)
                (∀ s : Fin L, validStage s) →
                (∀ (s : Fin L) (hs : s.1 + 1 < L) (j : Fin (S_st s.succ)),
                  totDst s j =
                    totSrc ⟨s.1 + 1, hs⟩ (Fin.cast (congrArg S_st (Fin.ext rfl)) j)) →
                (∀ v0 : ∀ i : Fin (S_st 0), Fin (cap_st 0 i) → Bool,
                  ∃! chainBuf : ∀ s : Fin (L + 1), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool,
                    chainBuf 0 = v0 ∧
                    ∀ s : Fin L, valMatchesStage s (chainBuf s.castSucc) (chainBuf s.succ)) ∧
                N_chain.eval x =
                  if (∀ (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)),
                        actBuf0 i pos =
                          decide (pos.1 < totSrc ⟨0, by omega⟩ (Fin.cast (congrArg S_st (Fin.ext rfl)) i))) ∧
                     (∀ (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)),
                        actBufL j pos =
                          decide (pos.1 < totDst ⟨L - 1, by omega⟩
                            (Fin.cast (congrArg S_st (Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega))) j))) ∧
                     (∃ chainBuf : ∀ s : Fin (L + 1), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool,
                        chainBuf 0 = valBuf0 ∧ chainBuf (Fin.last L) = valBufL ∧
                        ∀ s : Fin L, valMatchesStage s (chainBuf s.castSucc) (chainBuf s.succ))
                  then 1 else 0) ∧
              (N_chain.size : ℝ) ≤
                (C_es : ℝ) *
                  ∑ s : Fin L,
                    ((((∑ i : Fin (S_st s.castSucc),
                          (2 ^ k_src s i * (k_src s i + 1) ^ 2 *
                              (B_s_out s + B_pos s + k_src s i + 2) +
                           2 ^ k_chk_out s i * (k_chk_out s i + 1) ^ 2 *
                              (B_e s + B_pos s + k_chk_out s i + 2) +
                           (D_out s + K_out s i + 1) * (B_pos s + 1) ^ 2 +
                           2 ^ k_rr_src s i * (k_rr_src s i + 1) ^ 2 *
                              (B_pos s + k_rr_src s i + 2)) +
                        ∑ j : Fin (S_st s.succ),
                          (2 ^ k_dst s j * (k_dst s j + 1) ^ 2 *
                              (B_s_in s + B_pos s + k_dst s j + 2) +
                           2 ^ k_chk_in s j * (k_chk_in s j + 1) ^ 2 *
                              (B_e s + B_pos s + k_chk_in s j + 2) +
                           (D_in s + K_in s j + 1) * (B_pos s + 1) ^ 2 +
                           2 ^ k_rr_dst s j * (k_rr_dst s j + 1) ^ 2 *
                              (B_pos s + k_rr_dst s j + 2)) +
                        stageInW s + 1 : ℕ) : ℝ) +
                       C_rt * (M_st s : ℝ) *
                         ((B_e s + 2 * B_pos s + w_chk s + 1 : ℕ) : ℝ) * (h_st s : ℝ) ^ ζ))) := by
  sorry

end SimpleOmega94
