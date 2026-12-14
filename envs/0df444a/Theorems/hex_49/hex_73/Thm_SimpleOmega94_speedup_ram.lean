-- Prove2me | Theorems.hex_49.hex_73.Thm_SimpleOmega94_speedup_ram
-- name    : SimpleOmega94.speedup_ram
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T21:37:46.727122+00:00
-- url     : https://prove2.me/theorems/49735b3e-f9ce-549b-be47-4e5a39912eb2
-- title:
--   Single-Clock Speedup RAM Simulator and Diagonalization
-- statement:
--   This theorem constructs the universal single-clock nondeterministic word-RAM simulator `Sim` and its diagonalizing counterpart `diagProg` for Step 3 of Theorem 8.2 (`SimpleOmega94.single_clock_speedup`). There exists an absolute constant $C_{\mathrm{sim}} \ge 1$ such that for every fixed halving-pass word-RAM `progH3 : RAMProgram` from Proposition 7.4(2), there exist fixed word-RAM programs `Sim` and `diagProg` (independent of $p, w, \ell, R, T, j, \mathcal{B}$) satisfying:
--
--   1. **Unconditional diagonalization:** For every prime $p$, word width $w \ge 1$, time bound $T \ge 6$, and input tape $D : \mathbb{N} \to \mathrm{BitVec}\,w$,
--      $$
--      \mathrm{ramAcceptCount}_p(\mathrm{diagProg}, T, D) \;=\; 1 + \mathrm{ramAcceptCount}_p(\mathrm{Sim}, T - 6, D) \quad \text{in } \mathbb{F}_p.
--      $$
--
--   2. **Universal single-clock cell-network simulation:** Let $p$ be prime, $w \ge 4$, $\ell \ge 10 w$, $s_{\exp} < \nu < w$, $S = 2^{s_{\exp}}$, $\mu = \nu - s_{\exp}$, $N_b = 2^\mu$, $N_{\mathrm{pkt}} = \lfloor \ell / (10 w) \rfloor$, $2 p < 2^w$, and $1 \le R \le 2^w$. Suppose `progH3` satisfies the `(H3)` specification on a host graph $(H, \mathrm{numEdges}, \mathrm{src}, \mathrm{dst}, \mathrm{shift}, \mathrm{width})$ within time $T_{H3}$ and memory bound $\mathrm{memBound}$, producing cell decompositions indexed by $\iota \in \mathrm{Fin}\,\mathrm{numIdx}$. Suppose $U : \{0,1\}^\ell \to \mathbb{F}_p$ satisfies $U(0) = 1$ and evaluates every contiguous cell-packet slice of length $\le N_{\mathrm{pkt}}$ to the product $\prod_r \mathrm{cellVal}(D, \iota, \mathrm{start} + r, \zeta)$, and let $\mathcal{B}$ be a trivalent tensor network over $\mathbb{F}_p$ computing $U^{\otimes j}$ ($j \ge 1$). Then under the tape-capacity bound $R_D = 20 + (7 + 4\,\mathrm{numEdges}) + 16\,|\mathcal{B}| \le R$, word-size bounds, and time budget
--      $$
--      C_{\mathrm{sim}}\Bigl(T_{H3} + R_D + C_{\max} + O_{\max} + W_{\max} + P_{\max} w + \bigl(\lfloor P_{\max} / (j N_{\mathrm{pkt}}) \rfloor + 1\bigr)\bigl(j \ell + |\mathrm{Int}(\mathcal{B})| + |\mathcal{B}|(p + 1) + 1\bigr) + w + p + 1\Bigr) \;\le\; T_{\mathrm{Sim}},
--      $$
--      there exists an input tape $D : \mathbb{N} \to \mathrm{BitVec}\,w$ supported on $\{0, \dots, R - 1\}$ on which `Sim` halts on every coin sequence within $T_{\mathrm{Sim}}$ steps and satisfies
--      $$
--      \mathrm{ramAcceptCount}_p(\mathrm{Sim}, T_{\mathrm{Sim}}, D) \;=\; \sum_{\iota \in \mathrm{Fin}\,\mathrm{numIdx}} \sum_{\zeta} \prod_{c \in \mathrm{Fin}(\mathrm{numCells}(\iota))} \mathrm{cellVal}(D, \iota, c, \zeta).
--      $$
--
--   Combining this universal simulator with `speedup_bucketing` and `speedup_cell_eval` yields the diagonalization contradiction $Z(D) = 1 + Z(D)$ in $\mathbb{F}_p$ of Theorem 8.2.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Section 8 (Step 3: Universal single-clock RAM simulator `Sim` and diagonalization `diagProg`):**
Given the fixed halving-pass word-RAM `progH3 : RAMProgram` from Proposition 7.4(2), there exist
fixed `RAMProgram`s `Sim` and `diagProg` (independent of `p, w, ℓ, R, T, j, ℬ`) and an absolute
constant `C_sim ≥ 1` such that:
1. **Unconditional diagonalization:** For every prime `p`, `1 ≤ w`, `6 ≤ T`, and tape `D`,
   `ramAcceptCount p diagProg T D = 1 + ramAcceptCount p Sim (T - 6) D`;
2. **Single-clock cell-network simulation:** For every valid `(H3)` host tape `D_host`, cell
   decomposition `(numIdx, numCells, numOuterBundles, ...)`, chunk evaluator `U` with `U 0 = 1`
   evaluating every contiguous slice of cells fitting in `≤ N_pkt` packets, and trivalent
   compressed network `ℬ` computing `tensorPowFun j U`, there exists an explicit input tape `D`
   supported on `0 .. R_D - 1` (`R_D = 20 + (7 + 4 * numEdges) + 16 * ℬ.numVerts ≤ R`) such that
   within `T_Sim` steps `Sim` halts on every coin sequence and achieves
   `ramAcceptCount p Sim T_Sim D = ∑ ι, ∑ ζ, ∏ c, cellVal D ι c ζ`. -/
theorem speedup_ram :
    ∃ C_sim : ℕ, 1 ≤ C_sim ∧
      ∀ (progH3 : RAMProgram),
        ∃ (Sim diagProg : RAMProgram),
          -- (1) Unconditional diagonalization identity
          (∀ (p : ℕ) [Fact (Nat.Prime p)] (w T : ℕ) (D : ℕ → BitVec w),
            1 ≤ w → 6 ≤ T →
            ramAcceptCount p diagProg T D = 1 + ramAcceptCount p Sim (T - 6) D) ∧
          -- (2) Universal single-clock simulator
          ∀ (p : ℕ) [Fact (Nat.Prime p)]
            (w ℓ s_exp ν R T_H3 : ℕ)
            (hw : 4 ≤ w) (hℓ : 10 * w ≤ ℓ) (hsν : s_exp < ν)
            (hR1 : 1 ≤ R) (hRw : R ≤ 2 ^ w),
            let S : ℕ := 2 ^ s_exp
            let μ : ℕ := ν - s_exp
            let N_b : ℕ := 2 ^ μ
            let N_pkt : ℕ := ℓ / (10 * w)
            ν < w → 2 * p < 2 ^ w → 1 ≤ T_H3 →
            ∀ (H numEdges B u t ϱ : ℕ)
              (src dst : Fin numEdges → Fin H)
              (shift : Fin numEdges → (Fin μ → Bool))
              (width : Fin numEdges → ℕ)
              (numIdx : ℕ) (_hIdx : 0 < numIdx)
              (numCells : Fin numIdx → ℕ)
              (numOuterBundles : Fin numIdx → ℕ)
              (outerBundleWidth : (ι : Fin numIdx) → Fin (numOuterBundles ι) → ℕ)
              (cellOfOrig : (ι : Fin numIdx) → Fin H → (Fin μ → Bool) → Fin (numCells ι))
              (cellNumOrigs : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
              (cellOrigList : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                Fin (cellNumOrigs ι c) → Fin H × (Fin μ → Bool))
              (cellNumAux : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
              (cellAuxType : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                Fin (cellNumAux ι c) → ℕ)
              (cellNumIntBundles : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
              (cellIntBundleWidth : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                Fin (cellNumIntBundles ι c) → ℕ)
              (cellNumAtt : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
              (cellAtt : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                Fin (cellNumAtt ι c) → Fin 7 → ℕ),
              let memBound : ℕ := T_H3 + 7 + 4 * numEdges + 16
              -- `(H3)` specification of `progH3` on any tape agreeing with the host graph on `0 .. 6 + 4*numEdges`
              (∀ (D_in : ℕ → BitVec w),
                D_in 0 = BitVec.ofNat w μ →
                D_in 1 = BitVec.ofNat w H →
                D_in 2 = BitVec.ofNat w numEdges →
                D_in 3 = BitVec.ofNat w B →
                D_in 4 = BitVec.ofNat w u →
                D_in 5 = BitVec.ofNat w t →
                D_in 6 = BitVec.ofNat w ϱ →
                (∀ e : Fin numEdges,
                  D_in (7 + 4 * e.1 + 0) = BitVec.ofNat w (src e).1 ∧
                  D_in (7 + 4 * e.1 + 1) = BitVec.ofNat w (dst e).1 ∧
                  D_in (7 + 4 * e.1 + 2) = BitVec.ofNat w (bitsToNat (shift e)) ∧
                  D_in (7 + 4 * e.1 + 3) = BitVec.ofNat w (width e)) →
                (∀ coins : Fin T_H3 → Bool,
                  (ramRun progH3 D_in T_H3 coins).1.halted = true ∧
                  ∀ a : ℕ, memBound ≤ a →
                    (ramRun progH3 D_in T_H3 coins).1.mem a = D_in a) ∧
                ∃ eAcc :
                  { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true } ≃
                    Fin numIdx,
                  ∀ (acc : { coins : Fin T_H3 → Bool //
                      ramAccepts progH3 T_H3 D_in coins = true }),
                    let ι := eAcc acc
                    let mem := (ramRun progH3 D_in T_H3 acc.1).1.mem
                    let outPtr := (mem 0).toNat
                    outPtr + 6 ≤ memBound ∧
                    mem (outPtr + 0) = BitVec.ofNat w (numCells ι) ∧
                    mem (outPtr + 1) = BitVec.ofNat w (numOuterBundles ι) ∧
                    mem (outPtr + 2) = BitVec.ofNat w
                      (∑ b : Fin (numOuterBundles ι), outerBundleWidth ι b) ∧
                    (let cellOfOrigPtr := (mem (outPtr + 3)).toNat
                     cellOfOrigPtr + H * N_b ≤ memBound ∧
                     ∀ (v : Fin H) (x : Fin μ → Bool),
                       mem (cellOfOrigPtr + v.1 * N_b + bitsToNat x) =
                         BitVec.ofNat w (cellOfOrig ι v x).1) ∧
                    (let outerWPtr := (mem (outPtr + 4)).toNat
                     outerWPtr + numOuterBundles ι ≤ memBound ∧
                     ∀ b : Fin (numOuterBundles ι),
                       mem (outerWPtr + b.1) = BitVec.ofNat w (outerBundleWidth ι b)) ∧
                    (let cellRecPtr := (mem (outPtr + 5)).toNat
                     cellRecPtr + numCells ι ≤ memBound ∧
                     ∀ c : Fin (numCells ι),
                       let cp := (mem (cellRecPtr + c.1)).toNat
                       let nO := cellNumOrigs ι c
                       let nA := cellNumAux ι c
                       let nI := cellNumIntBundles ι c
                       let nT := cellNumAtt ι c
                       cp + 4 + 2 * nO + nA + nI + 7 * nT ≤ memBound ∧
                       mem (cp + 0) = BitVec.ofNat w nO ∧
                       mem (cp + 1) = BitVec.ofNat w nA ∧
                       mem (cp + 2) = BitVec.ofNat w nI ∧
                       mem (cp + 3) = BitVec.ofNat w nT ∧
                       (∀ q : Fin nO,
                         mem (cp + 4 + 2 * q.1) =
                           BitVec.ofNat w (cellOrigList ι c q).1.1 ∧
                         mem (cp + 4 + 2 * q.1 + 1) =
                           BitVec.ofNat w (bitsToNat (cellOrigList ι c q).2)) ∧
                       (∀ a : Fin nA,
                         mem (cp + 4 + 2 * nO + a.1) =
                           BitVec.ofNat w (cellAuxType ι c a)) ∧
                       (∀ b : Fin nI,
                         mem (cp + 4 + 2 * nO + nA + b.1) =
                           BitVec.ofNat w (cellIntBundleWidth ι c b)) ∧
                       (∀ (j' : Fin nT) (f : Fin 7),
                         mem (cp + 4 + 2 * nO + nA + nI + 7 * j'.1 + f.1) =
                           BitVec.ofNat w (cellAtt ι c j' f)))) →
              -- Chunk packet encoding (matching `speedup_cell_eval` word-for-word)
              let packPkts : (Fin N_pkt → Fin 10 → BitVec w) → (Fin ℓ → Bool) := fun pkts idx =>
                if h : idx.1 < N_pkt * (10 * w) then
                  let k := idx.1 / (10 * w)
                  let rem := idx.1 % (10 * w)
                  have hk : k < N_pkt := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)
                  have hf : rem / w < 10 := Nat.div_lt_of_lt_mul (by
                    have hmod : rem < 10 * w := Nat.mod_lt idx.1 (by omega)
                    rw [mul_comm]; exact hmod)
                  (pkts ⟨k, hk⟩ ⟨rem / w, hf⟩).getLsbD (rem % w)
                else false
              let packList : List (Fin 10 → BitVec w) → (Fin ℓ → Bool) := fun L =>
                packPkts (fun k => L.getD k.1 (fun _ => 0))
              let mkPkt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → BitVec w → (Fin 10 → BitVec w) :=
                fun a0 a1 a2 a3 a4 a5 a6 a7 w8 f =>
                  match f.1 with
                  | 0 => BitVec.ofNat w a0
                  | 1 => BitVec.ofNat w a1
                  | 2 => BitVec.ofNat w a2
                  | 3 => BitVec.ofNat w a3
                  | 4 => BitVec.ofNat w a4
                  | 5 => BitVec.ofNat w a5
                  | 6 => BitVec.ofNat w a6
                  | 7 => BitVec.ofNat w a7
                  | 8 => w8
                  | _ => 0
              let cellPktsOf : (ℕ → BitVec w) → (ι : Fin numIdx) →
                  ((b : Fin (numOuterBundles ι)) → Fin (outerBundleWidth ι b) → Bool) →
                  Fin (numCells ι) → List (Fin 10 → BitVec w) := fun D ι ζ c =>
                let nO := cellNumOrigs ι c
                let nA := cellNumAux ι c
                let nI := cellNumIntBundles ι c
                let nT := cellNumAtt ι c
                ((List.ofFn fun q : Fin nO =>
                  let vx := cellOrigList ι c q
                  let hasD : Bool := decide (vx.1.1 = 0 ∧ bitsToNat vx.2 * S < R)
                  mkPkt 1 c.1 q.1 vx.1.1 (bitsToNat vx.2) (if hasD then 1 else 0) 0 0 0 ::
                    if hasD then
                      List.ofFn fun row : Fin S =>
                        mkPkt 2 0 0 0 0 0 0 0
                          (if bitsToNat vx.2 * S + row.1 < R
                           then D (bitsToNat vx.2 * S + row.1) else 0)
                    else []).flatten) ++
                (List.ofFn fun a : Fin nA =>
                  mkPkt 3 c.1 a.1 (cellAuxType ι c a) 0 0 0 0 0) ++
                (List.ofFn fun b : Fin nI =>
                  mkPkt 6 c.1 b.1 (cellIntBundleWidth ι c b) 0 0 0 0 0) ++
                ((List.ofFn fun j' : Fin nT =>
                  if cellAtt ι c j' 5 = 0 then
                    let b := cellAtt ι c j' 6
                    let iw := if hb : b < nI then cellIntBundleWidth ι c ⟨b, hb⟩ else 0
                    [mkPkt 4 c.1 (cellAtt ι c j' 0) (cellAtt ι c j' 1) (cellAtt ι c j' 2)
                      (cellAtt ι c j' 3) (cellAtt ι c j' 4) b (BitVec.ofNat w iw)]
                  else
                    let b := cellAtt ι c j' 6
                    let aw := if hb : b < numOuterBundles ι then outerBundleWidth ι ⟨b, hb⟩ else 0
                    let numSub := (aw + w - 1) / w
                    List.ofFn fun s : Fin numSub =>
                      let subLen := min w (aw - s.1 * w)
                      let ζWord : BitVec w := BitVec.ofNat w
                        (∑ off : Fin subLen,
                          if hb : b < numOuterBundles ι then
                            if hoff : s.1 * w + off.1 < outerBundleWidth ι ⟨b, hb⟩ then
                              if ζ ⟨b, hb⟩ ⟨s.1 * w + off.1, hoff⟩ then 2 ^ off.1 else 0
                            else 0
                          else 0)
                      mkPkt 5 c.1 (cellAtt ι c j' 0) (cellAtt ι c j' 1) (cellAtt ι c j' 2)
                        (cellAtt ι c j' 3) (cellAtt ι c j' 4 + s.1 * w) subLen ζWord).flatten)
              let cellPktLen : (ι : Fin numIdx) → Fin (numCells ι) → ℕ := fun ι c =>
                (∑ q : Fin (cellNumOrigs ι c),
                  let vx := cellOrigList ι c q
                  1 + if vx.1.1 = 0 ∧ bitsToNat vx.2 * S < R then S else 0) +
                cellNumAux ι c +
                cellNumIntBundles ι c +
                (∑ j' : Fin (cellNumAtt ι c),
                  if cellAtt ι c j' 5 = 0 then 1
                  else
                    let b := cellAtt ι c j' 6
                    let aw := if hb : b < numOuterBundles ι then outerBundleWidth ι ⟨b, hb⟩ else 0
                    (aw + w - 1) / w)
              ∀ (cellVal : (ℕ → BitVec w) → (ι : Fin numIdx) → Fin (numCells ι) →
                  ((b : Fin (numOuterBundles ι)) → Fin (outerBundleWidth ι b) → Bool) → ZMod p)
                (U : (Fin ℓ → Bool) → ZMod p)
                (j : ℕ) (hj : 1 ≤ j)
                (ℬ : TensorNet (ZMod p) (j * ℓ))
                (C_max O_max W_max P_max T_Sim : ℕ),
                -- Chunk evaluator `U` and compressed network `ℬ`
                U (fun _ => false) = 1 →
                (∀ (D : ℕ → BitVec w) (ι : Fin numIdx)
                   (ζ : (b : Fin (numOuterBundles ι)) → Fin (outerBundleWidth ι b) → Bool)
                   (start len : ℕ) (hlen : start + len ≤ numCells ι),
                  let slicePkts : List (Fin 10 → BitVec w) :=
                    (List.ofFn fun r : Fin len =>
                      cellPktsOf D ι ζ ⟨start + r.1, by omega⟩).flatten
                  slicePkts.length ≤ N_pkt →
                  U (packList slicePkts) =
                    ∏ r : Fin len, cellVal D ι ⟨start + r.1, by omega⟩ ζ) →
                ℬ.isTrivalent →
                ℬ.eval = tensorPowFun j U →
                -- Word-size, tape-size, per-cell capacity, and runtime bounds
                let R_D : ℕ := 20 + (7 + 4 * numEdges) + 16 * ℬ.numVerts
                R_D ≤ R →
                H < 2 ^ w → numEdges < 2 ^ w → B < 2 ^ w → u < 2 ^ w → t < 2 ^ w → ϱ < 2 ^ w →
                (∀ e : Fin numEdges, width e < 2 ^ w) →
                ℓ < 2 ^ w → j < 2 ^ w →
                (∀ ι : Fin numIdx,
                  numCells ι ≤ C_max ∧
                  numOuterBundles ι ≤ O_max ∧
                  (∑ b : Fin (numOuterBundles ι), outerBundleWidth ι b) ≤ W_max ∧
                  (∑ c : Fin (numCells ι), cellPktLen ι c) ≤ P_max ∧
                  (∑ c : Fin (numCells ι), cellNumAtt ι c) ≤ P_max + 2 * O_max ∧
                  (∀ c : Fin (numCells ι),
                    cellPktLen ι c ≤ N_pkt ∧
                    (∀ a : Fin (cellNumAux ι c), cellAuxType ι c a < 2 ^ w) ∧
                    (∀ b : Fin (cellNumIntBundles ι c), cellIntBundleWidth ι c b < 2 ^ w) ∧
                    (∀ j' : Fin (cellNumAtt ι c),
                      cellAtt ι c j' 0 ≤ 1 ∧
                      cellAtt ι c j' 5 ≤ 1 ∧
                      (cellAtt ι c j' 5 = 0 → cellAtt ι c j' 6 < cellNumIntBundles ι c) ∧
                      (cellAtt ι c j' 5 = 1 → cellAtt ι c j' 6 < numOuterBundles ι) ∧
                      (∀ f : Fin 7, cellAtt ι c j' f < 2 ^ w) ∧
                      cellAtt ι c j' 4 +
                        (if h : cellAtt ι c j' 5 = 1 ∧ cellAtt ι c j' 6 < numOuterBundles ι
                         then outerBundleWidth ι ⟨cellAtt ι c j' 6, h.2⟩ else 0) < 2 ^ w))) →
                2 * (memBound + R_D + 32 + 2 * O_max + W_max + j * ℓ + ℬ.numIntEdges +
                     C_max + 1) < 2 ^ w →
                C_sim * (T_H3 + R_D + C_max + O_max + W_max + P_max * w +
                  (P_max / (j * N_pkt) + 1) *
                    (j * ℓ + ℬ.numIntEdges + ℬ.numVerts * (p + 1) + 1) +
                  w + p + 1) ≤ T_Sim →
                ∃ D : ℕ → BitVec w,
                  (∀ a : ℕ, R ≤ a → D a = 0) ∧
                  (∀ coins : Fin T_Sim → Bool,
                    (ramRun Sim D T_Sim coins).1.halted = true) ∧
                  ramAcceptCount p Sim T_Sim D =
                    ∑ ι : Fin numIdx,
                      ∑ ζ : (b : Fin (numOuterBundles ι)) → Fin (outerBundleWidth ι b) → Bool,
                        ∏ c : Fin (numCells ι), cellVal D ι c ζ := by
  sorry

end SimpleOmega94
