-- Prove2me | Theorems.hex_d2.hex_c6.Thm_SimpleOmega94_single_clock_speedup
-- name    : SimpleOmega94.single_clock_speedup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T22:48:22.589095+00:00
-- url     : https://prove2.me/theorems/d2c6470c-0121-5081-854b-504c9607851f
-- title:
--   Theorem 8.2: Single-Clock RAM Speed-Up and Diagonalization Contradiction
-- statement:
--   This theorem formalizes **Theorem 8.2 (Single-Clock RAM Speed-Up and Diagonalization Contradiction)**, the concluding contradiction of our proof of $\omega_F = \frac{9}{4}$ over every prime field $\mathbb{F}_p$.
--
--   Let $p$ be a prime and let $b_* \ge 2$ be a unit-reduction base. Suppose that over $\mathbb{F}_p = \mathrm{ZMod}\,p$:
--
--   1. **Table-independent $t$-beat halving pass (`hHalving2`, Proposition 7.4(2)):** For every active degree bound $\Delta \ge 1$, there exist constants $C \ge 2$, $C_{\mathrm{ram}} \ge 1$, and a single fixed word-RAM program `progH3` such that every closed masked network $\mathcal{M}$ on $N_b = 2^\mu$ blocks and $H$ positions with active degree $\le \Delta$, total width $X \ge 1$, max incident width/local degree $\le B$, and bundle widths divisible by $u \le B$ (with $b_*^{C t} \mid u$ and dyadic $r = 2^\varrho$ satisfying $C^t B H N_b / X \le r$ and $r^{C t} \le N_b$) expands as $\mathcal{M}.\mathrm{value} = \sum_{\iota \in \mathrm{Fin}\,\mathrm{numIdx}} \mathrm{val}(\mathcal{N}_\iota)$ over a shared dictionary of $\le C t$ auxiliary tables (arity $\le C B$, $\mathrm{vol}_{\mathbb{F}_p} \le C B^2$) satisfying:
--      - `(H1)` cell count $\le C^t H N_b$, outer bundle count $\le C^{2t}(B/u) H N_b$, and inter-cell wire width $\le 2 X / 2^t$;
--      - `(H2)` $\le C^t (B/u)$ original/auxiliary members and internal bundles/attachments per cell, total cell arity $\le C^t B$, and exact bijection between original vertices and cell entries;
--      - `(H3)` `progH3` halts within $T_{H3} = C_{\mathrm{ram}} C^t r^2 (B/u) H N_b (\lfloor \log_2(H N_b B + 2) \rfloor + 1)^{C_{\mathrm{ram}}}$ steps with accepting coin sequences in bijection with $\mathrm{Fin}\,\mathrm{numIdx}$, writing the exact cell descriptions and bundle wirings of $\mathcal{N}_\iota$ to memory.
--
--   2. **Polynomial-volume network compression (`hCompress`, Theorem 7.1):** For every $A \ge 1$ and $\xi, \varepsilon \in (0, 1)$, there exists $\ell_0 \ge 1$ such that for all $\ell \ge \ell_0$ and every $U : \{0,1\}^\ell \to \mathbb{F}_p$ with $\mathrm{vol}_{\mathbb{F}_p}(U) \le \ell^A$, there exists $1 \le j \le 2^{\ell^\xi}$ satisfying
--      $$
--      \mathrm{vol}_{\mathbb{F}_p}(U^{\otimes j}) \;\le\; j \cdot \ell^{1 + \varepsilon}.
--      $$
--
--   Then we derive a contradiction (**`False`**).
--
--   This theorem closes the entire proof of $\omega_{\mathbb{F}_p} \ge \frac{9}{4}$: once Proposition 7.4(2) and Theorem 7.1 are supplied under the hypothesis $\omega_{\mathbb{F}_p} < \frac{9}{4}$, `single_clock_speedup` immediately yields `False`.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Section 8 (Theorem 8.2: Single-clock RAM speed-up and diagonalization contradiction):**
Over any prime field `ZMod p` with unit-reduction base `b_star ≥ 2`, assuming:
1. `hHalving2`: Part (2) of Proposition 7.4 (`Thm_SimpleOmega94_halving_pass.lean`) over `ZMod p`
   (table-independent `t`-beat halving pass with shared auxiliary dictionary, `(H1)-(H2)` cell
   structure, and fixed word-RAM `progH3` satisfying `(H3)`);
2. `hCompress`: Theorem 7.1 (polynomial-volume network compression over `ZMod p`),

we derive **`False`** by building the universal single-clock simulator `Sim : RAMProgram`,
defining the diagonalizing program `diagProg` ("guess `b`; accept on `0`; run `Sim` on `1`"),
bucketing `diagProg`'s XOR-shifted trace network onto a degree-`≤ 3` binary-tree host, compressing
the cell-code evaluator `U_ℓ` into `ℬ`, and packing `(ℓ, R, j, host, ℬ)` into `D` so that
`Sim` halts in `≤ T / 2` steps with acceptance count `Z(D) mod p`, forcing
`Z(D) = 1 + Z(D)` in `ZMod p`. -/
theorem single_clock_speedup
    (p : ℕ) [Fact (Nat.Prime p)]
    (b_star : ℕ) (hb_star : 2 ≤ b_star)
    (hHalving2 :
      ∀ Δ : ℕ, 1 ≤ Δ →
        ∃ (C C_ram : ℕ) (progH3 : RAMProgram),
          2 ≤ C ∧ 1 ≤ C_ram ∧
          ∀ (mu numPos numEdges : ℕ)
            (src dst : Fin numEdges → Fin numPos)
            (shift : Fin numEdges → (Fin mu → Bool))
            (width : Fin numEdges → ℕ)
            (localDeg : Fin numPos → ℕ)
            (localPort : ∀ v : Fin numPos,
              Fin (localDeg v) → Σ e : Fin numEdges, Fin (width e) × Bool)
            (localPort_valid : ∀ v p',
              let info := localPort v p'
              (info.2.2 = false → src info.1 = v) ∧ (info.2.2 = true → dst info.1 = v))
            (B u t ϱ : ℕ),
            let H : ℕ := numPos
            let N_b : ℕ := 2 ^ mu
            let X : ℕ := 2 ^ mu * ∑ e : Fin numEdges, width e
            let r : ℕ := 2 ^ ϱ
            1 ≤ mu →
            (∀ v : Fin H,
              (Finset.univ.filter (fun e => src e = v)).card +
              (Finset.univ.filter (fun e => dst e = v)).card ≤ Δ) →
            1 ≤ X → 1 ≤ u → u ≤ B →
            (∀ e : Fin numEdges, u ∣ width e) →
            (∀ v : Fin H,
              (∑ e ∈ Finset.univ.filter (fun e => src e = v), width e) +
              (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e) ≤ B ∧
              localDeg v ≤
                (∑ e ∈ Finset.univ.filter (fun e => src e = v), width e) +
                (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e)) →
            1 ≤ t → b_star ^ (C * t) ∣ u →
            1 ≤ ϱ →
            (C : ℝ) ^ t * ((B * H * N_b : ℕ) : ℝ) / (X : ℝ) ≤ (r : ℝ) →
            r ^ (C * t) ≤ N_b →
            ∃ (numAuxTypes : ℕ)
              (auxArity : Fin numAuxTypes → ℕ)
              (auxTable : (a : Fin numAuxTypes) → (Fin (auxArity a) → Bool) → ZMod p),
              numAuxTypes ≤ C * t ∧
              (∀ a, auxArity a ≤ C * B) ∧
              (∀ a, netVol (ZMod p) (auxTable a) ≤ C * B ^ 2) ∧
              ∃ (numIdx : ℕ) (_hIdx : 0 < numIdx)
                (numCells : Fin numIdx → ℕ)
                (numOuterBundles : Fin numIdx → ℕ)
                (outerBundleWidth : (ι : Fin numIdx) → Fin (numOuterBundles ι) → ℕ)
                (cellOfOrig : (ι : Fin numIdx) → Fin H → (Fin mu → Bool) → Fin (numCells ι))
                (cellNumOrigs : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
                (cellOrigList : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                  Fin (cellNumOrigs ι c) → Fin H × (Fin mu → Bool))
                (cellNumAux : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
                (cellAuxType : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                  Fin (cellNumAux ι c) → Fin numAuxTypes)
                (cellNumIntBundles : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
                (cellIntBundleWidth : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                  Fin (cellNumIntBundles ι c) → ℕ)
                (cellNumAtt : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
                (cellAtt : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                  Fin (cellNumAtt ι c) → Fin 7 → ℕ)
                (origPortWire : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                  (q : Fin (cellNumOrigs ι c)) → Fin (localDeg (cellOrigList ι c q).1) →
                  (Σ b : Fin (cellNumIntBundles ι c), Fin (cellIntBundleWidth ι c b)) ⊕
                  (Σ b : Fin (numOuterBundles ι), Fin (outerBundleWidth ι b)))
                (auxPortWire : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                  (a : Fin (cellNumAux ι c)) → Fin (auxArity (cellAuxType ι c a)) →
                  (Σ b : Fin (cellNumIntBundles ι c), Fin (cellIntBundleWidth ι c b)) ⊕
                  (Σ b : Fin (numOuterBundles ι), Fin (outerBundleWidth ι b))),
                (∀ (table : ∀ v : Fin numPos, (Fin mu → Bool) → (Fin (localDeg v) → Bool) → ZMod p),
                  ({ mu := mu
                     numPos := numPos
                     numEdges := numEdges
                     src := src
                     dst := dst
                     shift := shift
                     width := width
                     localDeg := localDeg
                     localPort := localPort
                     localPort_valid := localPort_valid
                     table := table } : MaskedNet (ZMod p)).value =
                  ∑ ι : Fin numIdx,
                    ∑ ζ : (b : Fin (numOuterBundles ι)) → Fin (outerBundleWidth ι b) → Bool,
                      ∏ c : Fin (numCells ι),
                        ∑ intA : (b : Fin (cellNumIntBundles ι c)) →
                            Fin (cellIntBundleWidth ι c b) → Bool,
                          (∏ q : Fin (cellNumOrigs ι c),
                            let vx := cellOrigList ι c q
                            table vx.1 vx.2 fun p' =>
                              match origPortWire ι c q p' with
                              | Sum.inl ⟨b, off⟩ => intA b off
                              | Sum.inr ⟨b, off⟩ => ζ b off) *
                          (∏ a : Fin (cellNumAux ι c),
                            auxTable (cellAuxType ι c a) fun p' =>
                              match auxPortWire ι c a p' with
                              | Sum.inl ⟨b, off⟩ => intA b off
                              | Sum.inr ⟨b, off⟩ => ζ b off)) ∧
                (∀ ι : Fin numIdx,
                  numCells ι ≤ C ^ t * H * N_b ∧
                  numOuterBundles ι ≤ C ^ (2 * t) * (B / u) * H * N_b ∧
                  (∀ b : Fin (numOuterBundles ι), outerBundleWidth ι b ≤ C ^ t * B) ∧
                  (∑ b : Fin (numOuterBundles ι), outerBundleWidth ι b) * 2 ^ t ≤ 2 * X ∧
                  (∀ b : Fin (numOuterBundles ι),
                    (Finset.univ.filter fun cj : Σ c : Fin (numCells ι), Fin (cellNumAtt ι c) =>
                      cellAtt ι cj.1 cj.2 5 = 1 ∧ cellAtt ι cj.1 cj.2 6 = b.1).card ≤ 2)) ∧
                (∀ ι : Fin numIdx,
                  (∀ (v₀ : Fin H) (x₀ : Fin mu → Bool),
                    ∃! q : Fin (cellNumOrigs ι (cellOfOrig ι v₀ x₀)),
                      cellOrigList ι (cellOfOrig ι v₀ x₀) q = (v₀, x₀)) ∧
                  (∀ (c : Fin (numCells ι)) (q : Fin (cellNumOrigs ι c)),
                    cellOfOrig ι (cellOrigList ι c q).1 (cellOrigList ι c q).2 = c) ∧
                  (∀ c : Fin (numCells ι),
                    cellNumOrigs ι c + cellNumAux ι c ≤ C ^ t * (B / u) ∧
                    cellNumIntBundles ι c + cellNumAtt ι c ≤ C ^ t * (B / u) ∧
                    (∑ b : Fin (cellNumIntBundles ι c), cellIntBundleWidth ι c b) ≤ C ^ t * B ∧
                    (∑ q : Fin (cellNumOrigs ι c), localDeg (cellOrigList ι c q).1) +
                      (∑ a : Fin (cellNumAux ι c), auxArity (cellAuxType ι c a)) ≤ C ^ t * B ∧
                    (∀ b : Fin (cellNumIntBundles ι c),
                      (Finset.univ.filter fun j : Fin (cellNumAtt ι c) =>
                        cellAtt ι c j 5 = 0 ∧ cellAtt ι c j 6 = b.1).card ≤ 2) ∧
                    (∀ j : Fin (cellNumAtt ι c),
                      cellAtt ι c j 0 ≤ 1 ∧
                      (cellAtt ι c j 0 = 0 →
                        cellAtt ι c j 1 < cellNumOrigs ι c ∧
                        cellAtt ι c j 2 < numEdges ∧
                        cellAtt ι c j 3 ≤ 1) ∧
                      (cellAtt ι c j 0 = 1 →
                        cellAtt ι c j 1 < cellNumAux ι c) ∧
                      cellAtt ι c j 4 ≤ C * B ∧
                      cellAtt ι c j 5 ≤ 1 ∧
                      (cellAtt ι c j 5 = 0 → cellAtt ι c j 6 < cellNumIntBundles ι c) ∧
                      (cellAtt ι c j 5 = 1 → cellAtt ι c j 6 < numOuterBundles ι)) ∧
                    (∀ (q : Fin (cellNumOrigs ι c)) (p' : Fin (localDeg (cellOrigList ι c q).1)),
                      let info := localPort (cellOrigList ι c q).1 p'
                      ∃ j : Fin (cellNumAtt ι c),
                        cellAtt ι c j 0 = 0 ∧
                        cellAtt ι c j 1 = q.1 ∧
                        cellAtt ι c j 2 = info.1.1 ∧
                        cellAtt ι c j 3 = (if info.2.2 then 1 else 0) ∧
                        cellAtt ι c j 4 ≤ info.2.1.1 ∧
                        match origPortWire ι c q p' with
                        | Sum.inl ⟨b, off⟩ =>
                            cellAtt ι c j 5 = 0 ∧ cellAtt ι c j 6 = b.1 ∧
                            info.2.1.1 = cellAtt ι c j 4 + off.1
                        | Sum.inr ⟨b, off⟩ =>
                            cellAtt ι c j 5 = 1 ∧ cellAtt ι c j 6 = b.1 ∧
                            info.2.1.1 = cellAtt ι c j 4 + off.1) ∧
                    (∀ (q : Fin (cellNumOrigs ι c)) (p' : Fin (localDeg (cellOrigList ι c q).1))
                       (j : Fin (cellNumAtt ι c)),
                      let info := localPort (cellOrigList ι c q).1 p'
                      cellAtt ι c j 0 = 0 →
                      cellAtt ι c j 1 = q.1 →
                      cellAtt ι c j 2 = info.1.1 →
                      cellAtt ι c j 3 = (if info.2.2 then 1 else 0) →
                      ∀ (hlo : cellAtt ι c j 4 ≤ info.2.1.1),
                      (∀ (_h0 : cellAtt ι c j 5 = 0)
                         (hlt : cellAtt ι c j 6 < cellNumIntBundles ι c)
                         (hhi : info.2.1.1 < cellAtt ι c j 4 +
                           cellIntBundleWidth ι c ⟨cellAtt ι c j 6, hlt⟩),
                        origPortWire ι c q p' =
                          Sum.inl ⟨⟨cellAtt ι c j 6, hlt⟩,
                            ⟨info.2.1.1 - cellAtt ι c j 4, by omega⟩⟩) ∧
                      (∀ (_h1 : cellAtt ι c j 5 = 1)
                         (hlt : cellAtt ι c j 6 < numOuterBundles ι)
                         (hhi : info.2.1.1 < cellAtt ι c j 4 +
                           outerBundleWidth ι ⟨cellAtt ι c j 6, hlt⟩),
                        origPortWire ι c q p' =
                          Sum.inr ⟨⟨cellAtt ι c j 6, hlt⟩,
                            ⟨info.2.1.1 - cellAtt ι c j 4, by omega⟩⟩)) ∧
                    (∀ (a : Fin (cellNumAux ι c)) (p' : Fin (auxArity (cellAuxType ι c a))),
                      ∃ j : Fin (cellNumAtt ι c),
                        cellAtt ι c j 0 = 1 ∧
                        cellAtt ι c j 1 = a.1 ∧
                        cellAtt ι c j 4 ≤ p'.1 ∧
                        match auxPortWire ι c a p' with
                        | Sum.inl ⟨b, off⟩ =>
                            cellAtt ι c j 5 = 0 ∧ cellAtt ι c j 6 = b.1 ∧
                            p'.1 = cellAtt ι c j 4 + off.1
                        | Sum.inr ⟨b, off⟩ =>
                            cellAtt ι c j 5 = 1 ∧ cellAtt ι c j 6 = b.1 ∧
                            p'.1 = cellAtt ι c j 4 + off.1) ∧
                    (∀ (a : Fin (cellNumAux ι c)) (p' : Fin (auxArity (cellAuxType ι c a)))
                       (j : Fin (cellNumAtt ι c)),
                      cellAtt ι c j 0 = 1 →
                      cellAtt ι c j 1 = a.1 →
                      ∀ (hlo : cellAtt ι c j 4 ≤ p'.1),
                      (∀ (_h0 : cellAtt ι c j 5 = 0)
                         (hlt : cellAtt ι c j 6 < cellNumIntBundles ι c)
                         (hhi : p'.1 < cellAtt ι c j 4 +
                           cellIntBundleWidth ι c ⟨cellAtt ι c j 6, hlt⟩),
                        auxPortWire ι c a p' =
                          Sum.inl ⟨⟨cellAtt ι c j 6, hlt⟩,
                            ⟨p'.1 - cellAtt ι c j 4, by omega⟩⟩) ∧
                      (∀ (_h1 : cellAtt ι c j 5 = 1)
                         (hlt : cellAtt ι c j 6 < numOuterBundles ι)
                         (hhi : p'.1 < cellAtt ι c j 4 +
                           outerBundleWidth ι ⟨cellAtt ι c j 6, hlt⟩),
                        auxPortWire ι c a p' =
                          Sum.inr ⟨⟨cellAtt ι c j 6, hlt⟩,
                            ⟨p'.1 - cellAtt ι c j 4, by omega⟩⟩)))) ∧
                (let T_H3 : ℕ :=
                   C_ram * C ^ t * r ^ 2 * (B / u) * H * N_b *
                     (Nat.log 2 (H * N_b * B + 2) + 1) ^ C_ram
                 let memBound : ℕ := T_H3 + 7 + 4 * numEdges + 16
                 ∀ (w : ℕ) (D_in : ℕ → BitVec w),
                   16 * (T_H3 + 7 + 4 * numEdges + B + 1) < 2 ^ w →
                   D_in 0 = BitVec.ofNat w mu →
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
                        ∀ (v : Fin H) (x : Fin mu → Bool),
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
                              BitVec.ofNat w (cellAuxType ι c a).1) ∧
                          (∀ b : Fin nI,
                            mem (cp + 4 + 2 * nO + nA + b.1) =
                              BitVec.ofNat w (cellIntBundleWidth ι c b)) ∧
                          (∀ (j : Fin nT) (f : Fin 7),
                            mem (cp + 4 + 2 * nO + nA + nI + 7 * j.1 + f.1) =
                              BitVec.ofNat w (cellAtt ι c j f)))))
    (hCompress : ∀ (A : ℕ) (ξ ε : ℝ), 1 ≤ A → 0 < ξ → ξ < 1 → 0 < ε → ε < 1 →
      ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
        ∀ (ℓ : ℕ), ℓ₀ ≤ ℓ →
          ∀ (U : (Fin ℓ → Bool) → ZMod p),
            netVol (ZMod p) U ≤ ℓ ^ A →
            ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ ξ) ∧
              (netVol (ZMod p) (tensorPowFun j U) : ℝ) ≤ (j : ℝ) * (ℓ : ℝ) ^ (1 + ε)) :
    False := by
  sorry

end SimpleOmega94
