-- Prove2me | Theorems.hex_48.hex_db.Thm_SimpleOmega94_compression_batcher
-- name    : SimpleOmega94.compression_batcher
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T21:20:51.467809+00:00
-- url     : https://prove2.me/theorems/48dbf05f-7952-56ff-8cd7-3699106b85c8
-- title:
--   Compression Batcher: Bitonic Sorting, Arbitrary-Width Keyed Matching, and Single-Slot Seat-Pool Compiler
-- statement:
--   This theorem establishes an unconditional deterministic sorting, keyed matching, and universal seat-pool compilation engine over **every** field $K$ (without any wide-routing assumption). There exists an absolute constant $C_{\mathrm{bs}} \ge 1$ such that:
--
--   1. **Batcher bitonic sorting network:** For all $k, l_{\mathrm{key}}, v \in \mathbb{N}$, the $2^k$-item keyed sorting indicator `sortFun K k lkey v` has network volume
--      $$
--      \mathrm{vol}_K\bigl(\mathrm{sortFun}(K, k, l_{\mathrm{key}}, v)\bigr) \;\le\; C_{\mathrm{bs}} \cdot 2^k (k + 1)^2 (l_{\mathrm{key}} + v + k + 1).
--      $$
--
--   2. **Arbitrary-width local $1$-to-$1$ keyed matching:** For all $N_A, N_B, l_{\mathrm{key}}, v \in \mathbb{N}$ with $k := \max(1, \lceil \log_2(N_A + N_B) \rceil)$, the indicator `matchPairsFun` checking that active records in list $A$ (of length $N_A$) and list $B$ (of length $N_B$) have pairwise distinct $l_{\mathrm{key}}$-bit keys within each list and form a value-preserving bijection across $(A, B)$ satisfies
--      $$
--      \mathrm{vol}_K(\mathrm{matchPairsFun}) \;\le\; C_{\mathrm{bs}} \cdot 2^k (k + 1)^2 (l_{\mathrm{key}} + v + k + 2).
--      $$
--
--   3. **Single-slot universal seat-pool compiler:** Given $K_{\mathrm{seat}}$ universal seat tables $W_{\mathrm{seat}}(r)$ of arities $1 \le u_{\mathrm{seat}}(r) < 2^{B_p}$, $S$ physical seats of kinds $\mathrm{seatKind} : \mathrm{Fin}\,S \to \mathrm{Fin}\,K_{\mathrm{seat}}$ with total port count $\mathrm{totPorts} := \sum_s u_{\mathrm{seat}}(\mathrm{seatKind}(s))$, and $T_{\mathrm{in}}$ input bit-records carrying an activity bit, a $(B_v + B_p)$-bit key, and a payload bit, there is a concrete tensor network $\mathcal{N}$ over $K$ whose only vertices of degree $> 3$ are exact instances of $W_{\mathrm{seat}}(r)$ (all other vertices have degree $\le 3$), evaluating identically to
--      $$
--      \mathcal{N}.\mathrm{eval}(x) \;=\; \begin{cases} \displaystyle\prod_{s=0}^{S-1} W_{\mathrm{seat}}(\mathrm{seatKind}(s))(\mathrm{seatBits}(s)) & \text{if } \mathrm{validMatch}(x), \\ 0 & \text{otherwise,} \end{cases}
--      $$
--      with network size $\mathcal{N}.\mathrm{size} \le C_{\mathrm{bs}} \cdot 2^k (k + 1)^2 (B_v + B_p + k + 2)$ where $k := \max(1, \lceil \log_2(T_{\mathrm{in}} + \mathrm{totPorts}) \rceil)$.
--
--   These three deterministic compilers provide the local sorting, keyed bijection-checking, and universal seat-pool wiring primitives for the dyadic router and arity-raising rounds of Theorem 7.1 (`SimpleOmega94.network_compression`).

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Batcher Bitonic Sorting, Arbitrary-Width Local Keyed Matching, and Single-Slot Universal
Seat-Pool Compiler (`compression_batcher`):**
Over EVERY field `K` (with no wide-routing assumption), there exists an absolute constant
`C_bs ≥ 1` such that:
1. **Batcher bitonic sorting network on `sortFun`:** For all `k, lkey, v : ℕ`,
   `netVol K (sortFun K k lkey v) ≤ C_bs * 2^k * (k + 1)^2 * (lkey + v + k + 1)`.
2. **Arbitrary-width local 1-to-1 keyed active-record matching (`matchPairsFun`):** For all
   `N_A, N_B, lkey, v : ℕ` with `k := max 1 (Nat.clog 2 (N_A + N_B))`,
   `netVol K matchPairsFun ≤ C_bs * 2^k * (k + 1)^2 * (lkey + v + k + 2)`.
3. **Single-slot universal seat-pool compiler (`seatPoolNet`):** Given `K_seat` universal seat
   tables `W_seat r` (`1 ≤ u_seat r < 2^B_p`, `W_seat r (false, ...) = 1`), `S` physical seats
   `seatKind : Fin S → Fin K_seat` (`totPorts := ∑ s, u_seat (seatKind s)`), and `T_in` input
   bit-records `(act, key, bit)` (`key` of `B_v + B_p` bits), there is a concrete `TensorNet K`
   whose only vertices of degree `> 3` are exact instances of `W_seat r`, evaluating to
   `if validMatch then ∏ s, W_seat (seatKind s) (seatBits s) else 0`, of size
   `≤ C_bs * 2^k * (k + 1)^2 * (B_v + B_p + k + 2)` where `k := max 1 (Nat.clog 2 (T_in + totPorts))`. -/
theorem compression_batcher :
    ∃ C_bs : ℕ, 1 ≤ C_bs ∧
      -- =======================================================================
      -- PART 1: Deterministic Batcher bitonic sorting bound on `sortFun`
      -- =======================================================================
      (∀ (K : Type) [Field K] (k lkey v : ℕ),
        netVol K (sortFun K k lkey v) ≤
          C_bs * 2 ^ k * (k + 1) ^ 2 * (lkey + v + k + 1)) ∧
      -- =======================================================================
      -- PART 2: Arbitrary-width local 1-to-1 keyed active-record matching
      -- =======================================================================
      (∀ (K : Type) [Field K] (N_A N_B lkey v : ℕ),
        let k : ℕ := max 1 (Nat.clog 2 (N_A + N_B))
        let recW : ℕ := 1 + lkey + v
        let matchPairsFun : (Fin ((N_A + N_B) * recW) → Bool) → K := fun input =>
          let actA (i : Fin N_A) : Bool :=
            input ⟨i.1 * recW, by
              have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
          let keyA (i : Fin N_A) : ℕ :=
            bitsToNat fun b : Fin lkey =>
              input ⟨i.1 * recW + 1 + b.1, by
                have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                  Nat.mul_le_mul_right recW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
          let valA (i : Fin N_A) (b : Fin v) : Bool :=
            input ⟨i.1 * recW + 1 + lkey + b.1, by
              have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
          let actB (j : Fin N_B) : Bool :=
            input ⟨(N_A + j.1) * recW, by
              have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
          let keyB (j : Fin N_B) : ℕ :=
            bitsToNat fun b : Fin lkey =>
              input ⟨(N_A + j.1) * recW + 1 + b.1, by
                have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                  Nat.mul_le_mul_right recW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
          let valB (j : Fin N_B) (b : Fin v) : Bool :=
            input ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
              have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                Nat.mul_le_mul_right recW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
          if (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
             (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
             (∀ i : Fin N_A, actA i = true →
               ∃ j : Fin N_B, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
             (∀ j : Fin N_B, actB j = true →
               ∃ i : Fin N_A, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
          then 1 else 0
        netVol K matchPairsFun ≤
          C_bs * 2 ^ k * (k + 1) ^ 2 * (lkey + v + k + 2)) ∧
      -- =======================================================================
      -- PART 3: Single-slot universal seat-pool compiler
      -- =======================================================================
      (∀ (K : Type) [Field K] (K_seat : ℕ)
        (u_seat : Fin K_seat → ℕ)
        (W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K)
        (_hPos : ∀ r : Fin K_seat, 1 ≤ u_seat r)
        (S : ℕ) (seatKind : Fin S → Fin K_seat)
        (T_in B_v B_p : ℕ)
        (_hBp : ∀ r : Fin K_seat, u_seat r < 2 ^ B_p),
        let totPorts : ℕ := ∑ s : Fin S, u_seat (seatKind s)
        let k : ℕ := max 1 (Nat.clog 2 (T_in + totPorts))
        let inRecW : ℕ := 1 + (B_v + B_p) + 1
        let seatMetaW : ℕ := 1 + B_v + B_p
        let totIn : ℕ := T_in * inRecW + S * seatMetaW
        ∃ N : TensorNet K totIn,
          (∀ v : Fin N.numVerts,
            N.deg v ≤ 3 ∨
            ∃ (r : Fin K_seat) (hdeg : N.deg v = u_seat r),
              ∀ y : Fin (N.deg v) → Bool,
                N.table v y = W_seat r (fun q => y (Fin.cast hdeg.symm q))) ∧
          (∀ x : Fin totIn → Bool,
            let actIn (i : Fin T_in) : Bool :=
              x ⟨i.1 * inRecW, by
                have h1 : (i.1 + 1) * inRecW ≤ T_in * inRecW :=
                  Nat.mul_le_mul_right inRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩
            let keyIn (i : Fin T_in) : ℕ :=
              bitsToNat fun b : Fin (B_v + B_p) =>
                x ⟨i.1 * inRecW + 1 + b.1, by
                  have h1 : (i.1 + 1) * inRecW ≤ T_in * inRecW :=
                    Nat.mul_le_mul_right inRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩
            let bitIn (i : Fin T_in) : Bool :=
              x ⟨i.1 * inRecW + 1 + (B_v + B_p), by
                have h1 : (i.1 + 1) * inRecW ≤ T_in * inRecW :=
                  Nat.mul_le_mul_right inRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inRecW] at h1 ⊢; omega⟩
            let actSeat (s : Fin S) : Bool :=
              x ⟨T_in * inRecW + s.1 * seatMetaW, by
                have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW :=
                  Nat.mul_le_mul_right seatMetaW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
            let vIdSeat (s : Fin S) : ℕ :=
              bitsToNat fun b : Fin B_v =>
                x ⟨T_in * inRecW + s.1 * seatMetaW + 1 + b.1, by
                  have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW :=
                    Nat.mul_le_mul_right seatMetaW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
            let degSeat (s : Fin S) : ℕ :=
              bitsToNat fun b : Fin B_p =>
                x ⟨T_in * inRecW + s.1 * seatMetaW + 1 + B_v + b.1, by
                  have h1 : (s.1 + 1) * seatMetaW ≤ S * seatMetaW :=
                    Nat.mul_le_mul_right seatMetaW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
            let portAct (s : Fin S) (p : Fin (u_seat (seatKind s))) : Bool :=
              actSeat s && decide (p.1 < degSeat s)
            let portKey (s : Fin S) (p : Fin (u_seat (seatKind s))) : ℕ :=
              vIdSeat s + 2 ^ B_v * p.1
            let validMatch : Prop :=
              (∀ s : Fin S, actSeat s = true → degSeat s ≤ u_seat (seatKind s)) ∧
              (∀ i₁ i₂ : Fin T_in, actIn i₁ = true → actIn i₂ = true → keyIn i₁ = keyIn i₂ → i₁ = i₂) ∧
              (∀ s₁ s₂ : Fin S, ∀ (p₁ : Fin (u_seat (seatKind s₁))) (p₂ : Fin (u_seat (seatKind s₂))),
                portAct s₁ p₁ = true → portAct s₂ p₂ = true →
                portKey s₁ p₁ = portKey s₂ p₂ → (⟨s₁, p₁⟩ : Σ s, Fin (u_seat (seatKind s))) = ⟨s₂, p₂⟩) ∧
              (∀ i : Fin T_in, actIn i = true →
                ∃ (s : Fin S) (p : Fin (u_seat (seatKind s))),
                  portAct s p = true ∧ portKey s p = keyIn i) ∧
              (∀ (s : Fin S) (p : Fin (u_seat (seatKind s))), portAct s p = true →
                ∃ i : Fin T_in, actIn i = true ∧ keyIn i = portKey s p)
            let seatBits (s : Fin S) (p : Fin (u_seat (seatKind s))) : Bool :=
              if h : portAct s p = true ∧ ∃ i : Fin T_in, actIn i = true ∧ keyIn i = portKey s p then
                bitIn (Classical.choose h.2)
              else false
            N.eval x =
              if validMatch then
                ∏ s : Fin S, W_seat (seatKind s) (seatBits s)
              else 0) ∧
          N.size ≤ C_bs * 2 ^ k * (k + 1) ^ 2 * (B_v + B_p + k + 2)) := by
  sorry

end SimpleOmega94
