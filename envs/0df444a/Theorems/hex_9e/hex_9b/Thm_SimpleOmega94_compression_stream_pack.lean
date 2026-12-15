-- Prove2me | Theorems.hex_9e.hex_9b.Thm_SimpleOmega94_compression_stream_pack
-- name    : SimpleOmega94.compression_stream_pack
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T22:57:29.068944+00:00
-- url     : https://prove2.me/theorems/9e9ba59a-265f-5239-98e1-158350b5beed
-- title:
--   Compression Stream Pack: Batcher Run Expansion, Wide-Chunk Stream Packing, and Canonical Seat Assignment
-- statement:
--   This theorem establishes three unconditional trivalent compilation engines for Step 2 of Proposition 7.6 (`SimpleOmega94.network_compression`) over **every** field $K$ (with no wide-routing assumption). There exists an absolute constant $C_{\mathrm{sp}} \ge 1$ such that:
--
--   1. **Unconditional Batcher run-length expansion (`batcherRunExpandFun`):** For all $R_{\mathrm{run}}, T_{\mathrm{buf}}, B_{\mathrm{pos}}, W_{\mathrm{tag}} \in \mathbb{N}$ with $T_{\mathrm{buf}} < 2^{B_{\mathrm{pos}}}$ (and no $c \cdot h$ width restriction):
--      - *(1a)* For every run-length profile $\mathrm{len} : \mathrm{Fin}\,R_{\mathrm{run}} \to \mathbb{N}$ with $\sum_r \mathrm{len}(r) \le T_{\mathrm{buf}}$ and tags $\mathrm{tag} : \mathrm{Fin}\,R_{\mathrm{run}} \to \{0,1\}^{W_{\mathrm{tag}}}$, there exists a **unique** canonical expanded buffer $(\mathrm{act}, \mathrm{tagOut}, \mathrm{offOut})$ on $\mathrm{Fin}\,T_{\mathrm{buf}}$ placing each run $r$ contiguously at $[\mathrm{prefSum}(r), \mathrm{prefSum}(r) + \mathrm{len}(r))$ with its tag and local offset and zero-pinning all positions beyond $\sum_r \mathrm{len}(r)$.
--      - *(1b)* Over every field $K$, the indicator `batcherRunExpandFun` has network volume
--        $$
--        \mathrm{vol}_K(\mathrm{batcherRunExpandFun}) \;\le\; C_{\mathrm{sp}} \cdot 2^k (k + 1)^2 (B_{\mathrm{pos}} + W_{\mathrm{tag}} + k + 2),
--        $$
--        where $k := \max(1, \lceil \log_2(R_{\mathrm{run}} + T_{\mathrm{buf}}) \rceil)$.
--
--   2. **Wide-chunk stream packing and unpacking (`chunkStreamPackFun`):** For all $D_{\mathrm{str}}, T_{\mathrm{bits}}, w_{\mathrm{chk}}, B_s, B_{\mathrm{pos}} \in \mathbb{N}$ with $w_{\mathrm{chk}} \ge 1$, $D_{\mathrm{str}} \le 2^{B_s}$, $T_{\mathrm{bits}} + w_{\mathrm{chk}} + D_{\mathrm{str}} < 2^{B_{\mathrm{pos}}}$, and $K_{\mathrm{chk}} := \lceil T_{\mathrm{bits}} / w_{\mathrm{chk}} \rceil + D_{\mathrm{str}}$:
--      - *(2a)* For every stream-length vector $\mathrm{len} : \mathrm{Fin}\,D_{\mathrm{str}} \to \mathbb{N}$ with $\sum_d \mathrm{len}(d) \le T_{\mathrm{bits}}$, the total chunk count obeys $\sum_d \lceil \mathrm{len}(d) / w_{\mathrm{chk}} \rceil \le K_{\mathrm{chk}}$, and for every stream bit payload there exists a **unique** canonical pair of bit-buffer records $(\mathrm{actBit}, \mathrm{strBit}, \mathrm{offBit}, \mathrm{valBit})$ on $\mathrm{Fin}\,T_{\mathrm{bits}}$ and $w_{\mathrm{chk}}$-bit wide-chunk records $(\mathrm{actChk}, \mathrm{strChk}, \mathrm{cidxChk}, \mathrm{payChk})$ on $\mathrm{Fin}\,K_{\mathrm{chk}}$ (with inactive records and partial tail bits zero-pinned).
--      - *(2b)* Over every field $K$, the indicator `chunkStreamPackFun` has network volume
--        $$
--        \mathrm{vol}_K(\mathrm{chunkStreamPackFun}) \;\le\; C_{\mathrm{sp}} \Bigl(2^{k_{\mathrm{sp}}} (k_{\mathrm{sp}} + 1)^2 (B_s + B_{\mathrm{pos}} + k_{\mathrm{sp}} + 2) + (D_{\mathrm{str}} + K_{\mathrm{chk}} + 1)(B_{\mathrm{pos}} + 1)^2\Bigr),
--        $$
--        where $k_{\mathrm{sp}} := \max(1, \lceil \log_2(D_{\mathrm{str}} + T_{\mathrm{bits}} + K_{\mathrm{chk}} w_{\mathrm{chk}}) \rceil)$.
--
--   3. **Canonical per-kind dyadic seat assignment (`canonicalSeatAssignFun`):** Given $K_{\mathrm{seat}}$ universal seat kinds with arities $1 \le u_{\mathrm{seat}}(r) < 2^{B_p}$, slot capacity $\mathrm{cap}$, per-kind seat counts $\mathrm{cap}_R(r) := \lfloor \mathrm{cap} / u_{\mathrm{seat}}(r) \rfloor$ with total $S_{\mathrm{cap}} := \sum_r \mathrm{cap}_R(r)$, and $K_{\mathrm{seat}} \le 2^{B_k}$:
--      - *(3a)* For every feasible cell-request vector $(\mathrm{actC}, \mathrm{vIdC}, \mathrm{kindC}, \mathrm{degC})$ on $\mathrm{Fin}\,T_{\mathrm{cells}}$ having valid kinds, pairwise distinct active vertex IDs, and $\sum_{c : \mathrm{actC}(c)} u_{\mathrm{seat}}(\mathrm{kindC}(c)) \le \mathrm{cap}$, there exists a **unique** canonical seat-metadata assignment $(\mathrm{actS}, \mathrm{vIdS}, \mathrm{degS})$ on $\mathrm{Fin}\,S_{\mathrm{cap}}$ that is prefix-active with strictly increasing `vIdS` within each kind, zero-pinned on inactive seats, and matches active cell requests $1$-to-$1$.
--      - *(3b)* Over every field $K$, the indicator `canonicalSeatAssignFun` has network volume
--        $$
--        \mathrm{vol}_K(\mathrm{canonicalSeatAssignFun}) \;\le\; C_{\mathrm{sp}} \Bigl(2^{k_{\mathrm{sa}}} (k_{\mathrm{sa}} + 1)^2 (B_v + B_k + B_p + k_{\mathrm{sa}} + 2) + K_{\mathrm{seat}}(B_v + 1)\Bigr),
--        $$
--        where $k_{\mathrm{sa}} := \max(1, \lceil \log_2(T_{\mathrm{cells}} + S_{\mathrm{cap}}) \rceil)$.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Step-2 Unconditional Batcher Run Expansion, Wide-Chunk Stream Packing, and Canonical
Dyadic Seat Assignment (`compression_stream_pack`):**
There exists an absolute constant `C_sp ≥ 1` such that:
1. **Unconditional Batcher run-length expansion (`batcherRunExpandFun`):**
   For ALL `R_run T_buf B_pos W_tag : ℕ` with `T_buf < 2 ^ B_pos` (with NO `c * h` width
   restriction!):
   - `(1a)` For every `len : Fin R_run → ℕ` and `tag : Fin R_run → (Fin W_tag → Bool)` with
     `∑ r, len r ≤ T_buf`, there exists a UNIQUE canonical buffer `(act, tagOut, offOut)`
     expanding the contiguous runs `(len r, tag r)` onto `Fin T_buf` (zero-pinned beyond total
     length).
   - `(1b)` Over every field `K`, the exact indicator `batcherRunExpandFun` has trivalent volume
     `≤ C_sp * 2 ^ k * (k + 1) ^ 2 * (B_pos + W_tag + k + 2)` where
     `k := max 1 (Nat.clog 2 (R_run + T_buf))`.
2. **Wide-chunk stream packing & unpacking (`chunkStreamPackFun`):**
   For ALL `D_str T_bits w_chk B_s B_pos : ℕ` with `1 ≤ w_chk`, `D_str ≤ 2 ^ B_s`,
   `T_bits + w_chk + D_str < 2 ^ B_pos`, and `K_chk := (T_bits + w_chk - 1) / w_chk + D_str`:
   - `(2a)` For every stream-length vector `len : Fin D_str → ℕ` with `∑ d, len d ≤ T_bits`,
     `∑ d, (len d + w_chk - 1) / w_chk ≤ K_chk`; and for every stream bit payload
     `pay : ∀ d : Fin D_str, Fin (len d) → Bool`, there exists a UNIQUE canonical pair of
     bit-buffer records `(actBit, strBit, offBit, valBit)` on `Fin T_bits` and wide-chunk
     records `(actChk, strChk, cidxChk, payChk)` on `Fin K_chk` (zero-pinned on inactive entries
     and partial tail bits) satisfying the exact stream-packing predicate.
   - `(2b)` Over every field `K`, the exact indicator `chunkStreamPackFun` has trivalent volume
     `≤ C_sp * (2 ^ k * (k + 1) ^ 2 * (B_s + B_pos + k + 2) + (D_str + K_chk + 1) * (B_pos + 1) ^ 2)`
     where `k := max 1 (Nat.clog 2 (D_str + T_bits + K_chk * w_chk))`.
3. **Canonical per-kind dyadic seat assignment (`canonicalSeatAssignFun`):**
   Given `K_seat` universal seat kinds with arities `1 ≤ u_seat r`, slot capacity `cap`,
   `S_cap := ∑ r : Fin K_seat, cap / u_seat r`, canonical prefix offsets
   `seatOff r := ∑ r' < r, cap / u_seat r'`, and `T_cells, B_v, B_k, B_p` with
   `K_seat ≤ 2 ^ B_k`, `∀ r, u_seat r < 2 ^ B_p`:
   - `(3a)` For every valid cell-request vector `(actC, vIdC, kindC, degC)` on `Fin T_cells`
     with active requests having `kindC c < K_seat`, pairwise distinct `vIdC c`, and
     `∑_{c | actC c} u_seat ⟨kindC c, _⟩ ≤ cap`, there exists a UNIQUE canonical seat-meta
     assignment `(actS, vIdS, degS)` on `Fin S_cap` (prefix-active with strictly increasing
     `vIdS` within each kind `r`, zero-pinned on inactive seats, and matching active cell
     requests 1-to-1).
   - `(3b)` Over every field `K`, the exact indicator `canonicalSeatAssignFun` has trivalent
     volume `≤ C_sp * (2 ^ k * (k + 1) ^ 2 * (B_v + B_k + B_p + k + 2) + K_seat * (B_v + 1))`
     where `k := max 1 (Nat.clog 2 (T_cells + S_cap))`. -/
theorem compression_stream_pack :
    ∃ C_sp : ℕ, 1 ≤ C_sp ∧
      -- =======================================================================
      -- PART 1: Unconditional Batcher run-length expansion (`batcherRunExpandFun`)
      -- =======================================================================
      ((∀ (R_run T_buf W_tag : ℕ)
          (len : Fin R_run → ℕ) (tag : Fin R_run → (Fin W_tag → Bool)),
          let prefSum (r : Fin R_run) : ℕ :=
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_run => r'.1 < r.1), len r'
          let totLen : ℕ := ∑ r : Fin R_run, len r
          totLen ≤ T_buf →
          ∃! data : (Fin T_buf → Bool) × (Fin T_buf → (Fin W_tag → Bool)) × (Fin T_buf → ℕ),
            let act := data.1
            let tagOut := data.2.1
            let offOut := data.2.2
            ∀ pos : Fin T_buf,
              if pos.1 < totLen then
                act pos = true ∧
                ∃ r : Fin R_run, prefSum r ≤ pos.1 ∧ pos.1 < prefSum r + len r ∧
                  tagOut pos = tag r ∧ offOut pos = pos.1 - prefSum r
              else
                act pos = false ∧ (∀ b : Fin W_tag, tagOut pos b = false) ∧ offOut pos = 0) ∧
       (∀ (K : Type) [Field K] (R_run T_buf B_pos W_tag : ℕ),
          T_buf < 2 ^ B_pos →
          let k : ℕ := max 1 (Nat.clog 2 (R_run + T_buf))
          let runW : ℕ := B_pos + W_tag
          let bufW : ℕ := 1 + W_tag + B_pos
          let totW : ℕ := R_run * runW + T_buf * bufW
          let batcherRunExpandFun : (Fin totW → Bool) → K := fun input =>
            let len (r : Fin R_run) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                input ⟨r.1 * runW + b.1, by
                  have h1 : (r.1 + 1) * runW ≤ R_run * runW :=
                    Nat.mul_le_mul_right runW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
            let tag (r : Fin R_run) (b : Fin W_tag) : Bool :=
              input ⟨r.1 * runW + B_pos + b.1, by
                have h1 : (r.1 + 1) * runW ≤ R_run * runW :=
                  Nat.mul_le_mul_right runW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
            let act (pos : Fin T_buf) : Bool :=
              input ⟨R_run * runW + pos.1 * bufW, by
                have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW :=
                  Nat.mul_le_mul_right bufW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
            let tagOut (pos : Fin T_buf) (b : Fin W_tag) : Bool :=
              input ⟨R_run * runW + pos.1 * bufW + 1 + b.1, by
                have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW :=
                  Nat.mul_le_mul_right bufW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
            let offOut (pos : Fin T_buf) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                input ⟨R_run * runW + pos.1 * bufW + 1 + W_tag + b.1, by
                  have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW :=
                    Nat.mul_le_mul_right bufW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
            let prefSum (r : Fin R_run) : ℕ :=
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_run => r'.1 < r.1), len r'
            let totLen : ℕ := ∑ r : Fin R_run, len r
            if totLen ≤ T_buf ∧
               (∀ pos : Fin T_buf,
                 if pos.1 < totLen then
                   act pos = true ∧
                   ∃ r : Fin R_run, prefSum r ≤ pos.1 ∧ pos.1 < prefSum r + len r ∧
                     tagOut pos = tag r ∧ offOut pos = pos.1 - prefSum r
                 else
                   act pos = false ∧ (∀ b : Fin W_tag, tagOut pos b = false) ∧ offOut pos = 0)
            then 1 else 0
          netVol K batcherRunExpandFun ≤
            C_sp * 2 ^ k * (k + 1) ^ 2 * (B_pos + W_tag + k + 2))) ∧
      -- =======================================================================
      -- PART 2: Wide-chunk stream packing & unpacking (`chunkStreamPackFun`)
      -- =======================================================================
      ((∀ (D_str T_bits w_chk : ℕ),
          1 ≤ w_chk →
          let K_chk : ℕ := (T_bits + w_chk - 1) / w_chk + D_str
          ∀ (len : Fin D_str → ℕ),
            let prefLen (d : Fin D_str) : ℕ :=
              ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), len d'
            let totBits : ℕ := ∑ d : Fin D_str, len d
            let numChk (d : Fin D_str) : ℕ := (len d + w_chk - 1) / w_chk
            let prefChk (d : Fin D_str) : ℕ :=
              ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), numChk d'
            let totChk : ℕ := ∑ d : Fin D_str, numChk d
            totBits ≤ T_bits →
            totChk ≤ K_chk ∧
            ∀ (pay : ∀ d : Fin D_str, Fin (len d) → Bool),
              ∃! data :
                  ((Fin T_bits → Bool) × (Fin T_bits → ℕ) × (Fin T_bits → ℕ) × (Fin T_bits → Bool)) ×
                  ((Fin K_chk → Bool) × (Fin K_chk → ℕ) × (Fin K_chk → ℕ) ×
                    (Fin K_chk → Fin w_chk → Bool)),
                let actBit := data.1.1
                let strBit := data.1.2.1
                let offBit := data.1.2.2.1
                let valBit := data.1.2.2.2
                let actChk := data.2.1
                let strChk := data.2.2.1
                let cidxChk := data.2.2.2.1
                let payChk := data.2.2.2.2
                (∀ pos : Fin T_bits,
                  if pos.1 < totBits then
                    actBit pos = true ∧
                    ∃ (d : Fin D_str) (hd : pos.1 - prefLen d < len d),
                      prefLen d ≤ pos.1 ∧ strBit pos = d.1 ∧ offBit pos = pos.1 - prefLen d ∧
                      valBit pos = pay d ⟨pos.1 - prefLen d, hd⟩
                  else
                    actBit pos = false ∧ strBit pos = 0 ∧ offBit pos = 0 ∧ valBit pos = false) ∧
                (∀ k : Fin K_chk,
                  if k.1 < totChk then
                    actChk k = true ∧
                    ∃ d : Fin D_str, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
                      strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d ∧
                      ∀ j : Fin w_chk,
                        if hj : (k.1 - prefChk d) * w_chk + j.1 < len d then
                          payChk k j = pay d ⟨(k.1 - prefChk d) * w_chk + j.1, hj⟩
                        else payChk k j = false
                  else
                    actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 ∧
                    ∀ j : Fin w_chk, payChk k j = false)) ∧
       (∀ (K : Type) [Field K] (D_str T_bits w_chk B_s B_pos : ℕ),
          1 ≤ w_chk → D_str ≤ 2 ^ B_s → T_bits + w_chk + D_str < 2 ^ B_pos →
          let K_chk : ℕ := (T_bits + w_chk - 1) / w_chk + D_str
          let k_sp : ℕ := max 1 (Nat.clog 2 (D_str + T_bits + K_chk * w_chk))
          let bitRecW : ℕ := 1 + B_s + B_pos + 1
          let chkRecW : ℕ := 1 + B_s + B_pos + w_chk
          let totW : ℕ := D_str * B_pos + T_bits * bitRecW + K_chk * chkRecW
          let chunkStreamPackFun : (Fin totW → Bool) → K := fun input =>
            let len (d : Fin D_str) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                input ⟨d.1 * B_pos + b.1, by
                  have h1 : (d.1 + 1) * B_pos ≤ D_str * B_pos :=
                    Nat.mul_le_mul_right B_pos (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW] at h1 ⊢; omega⟩
            let actBit (pos : Fin T_bits) : Bool :=
              input ⟨D_str * B_pos + pos.1 * bitRecW, by
                have h1 : (pos.1 + 1) * bitRecW ≤ T_bits * bitRecW :=
                  Nat.mul_le_mul_right bitRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
            let strBit (pos : Fin T_bits) : ℕ :=
              bitsToNat fun b : Fin B_s =>
                input ⟨D_str * B_pos + pos.1 * bitRecW + 1 + b.1, by
                  have h1 : (pos.1 + 1) * bitRecW ≤ T_bits * bitRecW :=
                    Nat.mul_le_mul_right bitRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
            let offBit (pos : Fin T_bits) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                input ⟨D_str * B_pos + pos.1 * bitRecW + 1 + B_s + b.1, by
                  have h1 : (pos.1 + 1) * bitRecW ≤ T_bits * bitRecW :=
                    Nat.mul_le_mul_right bitRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
            let valBit (pos : Fin T_bits) : Bool :=
              input ⟨D_str * B_pos + pos.1 * bitRecW + 1 + B_s + B_pos, by
                have h1 : (pos.1 + 1) * bitRecW ≤ T_bits * bitRecW :=
                  Nat.mul_le_mul_right bitRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bitRecW] at h1 ⊢; omega⟩
            let actChk (k : Fin K_chk) : Bool :=
              input ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW, by
                have h1 : (k.1 + 1) * chkRecW ≤ K_chk * chkRecW :=
                  Nat.mul_le_mul_right chkRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
            let strChk (k : Fin K_chk) : ℕ :=
              bitsToNat fun b : Fin B_s =>
                input ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + b.1, by
                  have h1 : (k.1 + 1) * chkRecW ≤ K_chk * chkRecW :=
                    Nat.mul_le_mul_right chkRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
            let cidxChk (k : Fin K_chk) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                input ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + b.1, by
                  have h1 : (k.1 + 1) * chkRecW ≤ K_chk * chkRecW :=
                    Nat.mul_le_mul_right chkRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
            let payChk (k : Fin K_chk) (j : Fin w_chk) : Bool :=
              input ⟨D_str * B_pos + T_bits * bitRecW + k.1 * chkRecW + 1 + B_s + B_pos + j.1, by
                have h1 : (k.1 + 1) * chkRecW ≤ K_chk * chkRecW :=
                  Nat.mul_le_mul_right chkRecW (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, chkRecW] at h1 ⊢; omega⟩
            let prefLen (d : Fin D_str) : ℕ :=
              ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), len d'
            let totBits : ℕ := ∑ d : Fin D_str, len d
            let numChk (d : Fin D_str) : ℕ := (len d + w_chk - 1) / w_chk
            let prefChk (d : Fin D_str) : ℕ :=
              ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_str => d'.1 < d.1), numChk d'
            let totChk : ℕ := ∑ d : Fin D_str, numChk d
            if totBits ≤ T_bits ∧
               (∀ pos : Fin T_bits,
                 if pos.1 < totBits then
                   actBit pos = true ∧
                   ∃ d : Fin D_str, prefLen d ≤ pos.1 ∧ pos.1 < prefLen d + len d ∧
                     strBit pos = d.1 ∧ offBit pos = pos.1 - prefLen d
                 else
                   actBit pos = false ∧ strBit pos = 0 ∧ offBit pos = 0 ∧ valBit pos = false) ∧
               (∀ k : Fin K_chk,
                 if k.1 < totChk then
                   actChk k = true ∧
                   ∃ d : Fin D_str, prefChk d ≤ k.1 ∧ k.1 < prefChk d + numChk d ∧
                     strChk k = d.1 ∧ cidxChk k = k.1 - prefChk d ∧
                     ∀ j : Fin w_chk,
                       if _hj : (k.1 - prefChk d) * w_chk + j.1 < len d then
                         ∃ hpos : prefLen d + ((k.1 - prefChk d) * w_chk + j.1) < T_bits,
                           payChk k j = valBit ⟨prefLen d + ((k.1 - prefChk d) * w_chk + j.1), hpos⟩
                       else payChk k j = false
                 else
                   actChk k = false ∧ strChk k = 0 ∧ cidxChk k = 0 ∧
                   ∀ j : Fin w_chk, payChk k j = false)
            then 1 else 0
          netVol K chunkStreamPackFun ≤
            C_sp * (2 ^ k_sp * (k_sp + 1) ^ 2 * (B_s + B_pos + k_sp + 2) +
              (D_str + K_chk + 1) * (B_pos + 1) ^ 2))) ∧
      -- =======================================================================
      -- PART 3: Canonical per-kind dyadic seat assignment (`canonicalSeatAssignFun`)
      -- =======================================================================
      (∀ (K_seat : ℕ) (u_seat : Fin K_seat → ℕ),
        (∀ r : Fin K_seat, 1 ≤ u_seat r) →
        ∀ (cap T_cells B_v B_k B_p : ℕ),
          K_seat ≤ 2 ^ B_k → (∀ r : Fin K_seat, u_seat r < 2 ^ B_p) →
          let capR (r : Fin K_seat) : ℕ := cap / u_seat r
          let S_cap : ℕ := ∑ r : Fin K_seat, capR r
          let seatOff (r : Fin K_seat) : ℕ :=
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin K_seat => r'.1 < r.1), capR r'
          let k_sa : ℕ := max 1 (Nat.clog 2 (T_cells + S_cap))
          -- (3a) Unique canonical seat-meta assignment for every feasible cell-request vector
          (∀ (actC : Fin T_cells → Bool) (vIdC kindC degC : Fin T_cells → ℕ),
            (∀ c : Fin T_cells, actC c = true → kindC c < K_seat) →
            (∀ c₁ c₂ : Fin T_cells, actC c₁ = true → actC c₂ = true →
              vIdC c₁ = vIdC c₂ → c₁ = c₂) →
            (∑ c : Fin T_cells,
              if h : actC c = true ∧ kindC c < K_seat then u_seat ⟨kindC c, h.2⟩ else 0) ≤ cap →
            ∃! data :
                (∀ r : Fin K_seat, Fin (capR r) → Bool) ×
                (∀ r : Fin K_seat, Fin (capR r) → ℕ) ×
                (∀ r : Fin K_seat, Fin (capR r) → ℕ),
              let actS := data.1
              let vIdS := data.2.1
              let degS := data.2.2
              (∀ (r : Fin K_seat) (i : Fin (capR r)),
                actS r i = false → vIdS r i = 0 ∧ degS r i = 0) ∧
              (∀ (r : Fin K_seat) (i : Fin (capR r)) (hi : i.1 + 1 < capR r),
                actS r ⟨i.1 + 1, hi⟩ = true →
                  actS r i = true ∧ vIdS r i < vIdS r ⟨i.1 + 1, hi⟩) ∧
              (∀ c : Fin T_cells, actC c = true →
                ∃ (r : Fin K_seat) (i : Fin (capR r)),
                  actS r i = true ∧ r.1 = kindC c ∧ vIdS r i = vIdC c ∧ degS r i = degC c) ∧
              (∀ (r : Fin K_seat) (i : Fin (capR r)), actS r i = true →
                ∃ c : Fin T_cells, actC c = true ∧ kindC c = r.1 ∧
                  vIdC c = vIdS r i ∧ degC c = degS r i)) ∧
          -- (3b) Trivalent indicator network bound
          (∀ (K : Type) [Field K],
            let cellRecW : ℕ := 1 + B_v + B_k + B_p
            let seatMetaW : ℕ := 1 + B_v + B_p
            let totIn : ℕ := T_cells * cellRecW + S_cap * seatMetaW
            let canonicalSeatAssignFun : (Fin totIn → Bool) → K := fun x =>
              let actC (c : Fin T_cells) : Bool :=
                x ⟨c.1 * cellRecW, by
                  have h1 : (c.1 + 1) * cellRecW ≤ T_cells * cellRecW :=
                    Nat.mul_le_mul_right cellRecW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
              let vIdC (c : Fin T_cells) : ℕ :=
                bitsToNat fun b : Fin B_v =>
                  x ⟨c.1 * cellRecW + 1 + b.1, by
                    have h1 : (c.1 + 1) * cellRecW ≤ T_cells * cellRecW :=
                      Nat.mul_le_mul_right cellRecW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
              let kindC (c : Fin T_cells) : ℕ :=
                bitsToNat fun b : Fin B_k =>
                  x ⟨c.1 * cellRecW + 1 + B_v + b.1, by
                    have h1 : (c.1 + 1) * cellRecW ≤ T_cells * cellRecW :=
                      Nat.mul_le_mul_right cellRecW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
              let degC (c : Fin T_cells) : ℕ :=
                bitsToNat fun b : Fin B_p =>
                  x ⟨c.1 * cellRecW + 1 + B_v + B_k + b.1, by
                    have h1 : (c.1 + 1) * cellRecW ≤ T_cells * cellRecW :=
                      Nat.mul_le_mul_right cellRecW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, cellRecW] at h1 ⊢; omega⟩
              let actS (r : Fin K_seat) (i : Fin (capR r)) : Bool :=
                x ⟨T_cells * cellRecW + (seatOff r + i.1) * seatMetaW, by
                  have hlt : seatOff r + i.1 < S_cap := by
                    have hsplit : S_cap =
                        (∑ r' : Fin K_seat, if r'.1 < r.1 then capR r' else 0) +
                        (∑ r' : Fin K_seat, if ¬ (r'.1 < r.1) then capR r' else 0) := by
                      dsimp only [S_cap]; rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun r' _ => ?_; split_ifs <;> omega
                    have hge : capR r ≤ ∑ r' : Fin K_seat, if ¬ (r'.1 < r.1) then capR r' else 0 := by
                      simpa using Finset.single_le_sum
                        (f := fun r' : Fin K_seat => if ¬ (r'.1 < r.1) then capR r' else 0)
                        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                    have hso : seatOff r = ∑ r' : Fin K_seat, if r'.1 < r.1 then capR r' else 0 := by
                      dsimp only [seatOff]; rw [Finset.sum_filter]
                    have hi : i.1 < capR r := i.2
                    omega
                  have h1 : (seatOff r + i.1 + 1) * seatMetaW ≤ S_cap * seatMetaW :=
                    Nat.mul_le_mul_right seatMetaW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
              let vIdS (r : Fin K_seat) (i : Fin (capR r)) : ℕ :=
                bitsToNat fun b : Fin B_v =>
                  x ⟨T_cells * cellRecW + (seatOff r + i.1) * seatMetaW + 1 + b.1, by
                    have hlt : seatOff r + i.1 < S_cap := by
                      have hsplit : S_cap =
                          (∑ r' : Fin K_seat, if r'.1 < r.1 then capR r' else 0) +
                          (∑ r' : Fin K_seat, if ¬ (r'.1 < r.1) then capR r' else 0) := by
                        dsimp only [S_cap]; rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun r' _ => ?_; split_ifs <;> omega
                      have hge : capR r ≤ ∑ r' : Fin K_seat, if ¬ (r'.1 < r.1) then capR r' else 0 := by
                        simpa using Finset.single_le_sum
                          (f := fun r' : Fin K_seat => if ¬ (r'.1 < r.1) then capR r' else 0)
                          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                      have hso : seatOff r = ∑ r' : Fin K_seat, if r'.1 < r.1 then capR r' else 0 := by
                        dsimp only [seatOff]; rw [Finset.sum_filter]
                      have hi : i.1 < capR r := i.2
                      omega
                    have h1 : (seatOff r + i.1 + 1) * seatMetaW ≤ S_cap * seatMetaW :=
                      Nat.mul_le_mul_right seatMetaW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
              let degS (r : Fin K_seat) (i : Fin (capR r)) : ℕ :=
                bitsToNat fun b : Fin B_p =>
                  x ⟨T_cells * cellRecW + (seatOff r + i.1) * seatMetaW + 1 + B_v + b.1, by
                    have hlt : seatOff r + i.1 < S_cap := by
                      have hsplit : S_cap =
                          (∑ r' : Fin K_seat, if r'.1 < r.1 then capR r' else 0) +
                          (∑ r' : Fin K_seat, if ¬ (r'.1 < r.1) then capR r' else 0) := by
                        dsimp only [S_cap]; rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun r' _ => ?_; split_ifs <;> omega
                      have hge : capR r ≤ ∑ r' : Fin K_seat, if ¬ (r'.1 < r.1) then capR r' else 0 := by
                        simpa using Finset.single_le_sum
                          (f := fun r' : Fin K_seat => if ¬ (r'.1 < r.1) then capR r' else 0)
                          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                      have hso : seatOff r = ∑ r' : Fin K_seat, if r'.1 < r.1 then capR r' else 0 := by
                        dsimp only [seatOff]; rw [Finset.sum_filter]
                      have hi : i.1 < capR r := i.2
                      omega
                    have h1 : (seatOff r + i.1 + 1) * seatMetaW ≤ S_cap * seatMetaW :=
                      Nat.mul_le_mul_right seatMetaW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, seatMetaW] at h1 ⊢; omega⟩
              if (∀ c : Fin T_cells, actC c = true → kindC c < K_seat) ∧
                 (∀ c₁ c₂ : Fin T_cells, actC c₁ = true → actC c₂ = true →
                   vIdC c₁ = vIdC c₂ → c₁ = c₂) ∧
                 (∀ (r : Fin K_seat) (i : Fin (capR r)),
                   actS r i = false → vIdS r i = 0 ∧ degS r i = 0) ∧
                 (∀ (r : Fin K_seat) (i : Fin (capR r)) (hi : i.1 + 1 < capR r),
                   actS r ⟨i.1 + 1, hi⟩ = true →
                     actS r i = true ∧ vIdS r i < vIdS r ⟨i.1 + 1, hi⟩) ∧
                 (∀ c : Fin T_cells, actC c = true →
                   ∃ (r : Fin K_seat) (i : Fin (capR r)),
                     actS r i = true ∧ r.1 = kindC c ∧ vIdS r i = vIdC c ∧ degS r i = degC c) ∧
                 (∀ (r : Fin K_seat) (i : Fin (capR r)), actS r i = true →
                   ∃ c : Fin T_cells, actC c = true ∧ kindC c = r.1 ∧
                     vIdC c = vIdS r i ∧ degC c = degS r i)
              then 1 else 0
            netVol K canonicalSeatAssignFun ≤
              C_sp * (2 ^ k_sa * (k_sa + 1) ^ 2 * (B_v + B_k + B_p + k_sa + 2) +
                K_seat * (B_v + 1)))) := by
  sorry

end SimpleOmega94
