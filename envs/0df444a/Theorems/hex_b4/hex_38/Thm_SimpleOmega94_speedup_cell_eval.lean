-- Prove2me | Theorems.hex_b4.hex_38.Thm_SimpleOmega94_speedup_cell_eval
-- name    : SimpleOmega94.speedup_cell_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T17:23:47.959216+00:00
-- url     : https://prove2.me/theorems/b438511b-7ee4-551b-9304-3b05208e9833
-- title:
--   Packetized Multi-Cell Evaluator U_ℓ and Polynomial Trivalent Volume Bound
-- statement:
--   Let $p$ be a prime, $w \ge 4$ a word size, $\ell \ge 10 w$ a chunk bit-length, and $N_{\mathrm{pkt}} := \lfloor \ell / (10 w) \rfloor$ the number of fixed-size $10$-word packets fitting in a chunk of $\ell$ bits. Fix a bucketed degree-$\le 3$ host graph on $H < 2^w$ positions, $\mathrm{numEdges} < 2^w$ edges of uniform width $u < 2^w$, and $2^\mu$ blocks ($\mu = \nu - s_{\exp} \le w$, $S = 2^{s_{\exp}} < 2^w$, $1 \le R \le 2^w$) equipped with:
--
--   - a fixed-wiring trivalent template on $n_{V,r}$ vertices and $n_{E,r}$ internal edges for the root position $v_0 = 0$ whose local tables are computed by a fan-in-$2$ Boolean circuit of size $g_{\mathrm{tab}}$;
--   - constant trivalent tensor networks of at most $2u$ vertices and $0$ internal edges for every non-root position $v \neq 0$; and
--   - a fixed dictionary of $\mathrm{numAuxTypes} < 2^w$ auxiliary tables realized by trivalent tensor networks of at most $M_{\mathrm{auxV}}$ vertices, $M_{\mathrm{auxE}}$ internal edges, and arity at most $M_{\mathrm{auxArity}} < 2^w$, together with an internal-bundle width bound $1 \le M_W < 2^w$.
--
--   Then there exists an absolute constant $C_{\mathrm{ce}} \ge 1$ (independent of $p, w, \ell, s_{\exp}, \nu, R$, and the host and auxiliary data) and a chunk evaluator $U : \{0, 1\}^\ell \to \mathbb{F}_p$ such that:
--
--   $$
--   \mathrm{netVol}_{\mathbb{F}_p}(U) \;\le\; C_{\mathrm{ce}} \Bigl((N_{\mathrm{pkt}} + 1)^3 \bigl(\max(n_{V,r}, 2u, M_{\mathrm{auxV}}) + \max(n_{E,r}, M_{\mathrm{auxE}}) + \max(3u, M_{\mathrm{auxArity}}) + M_W + H + S + \mathrm{numAuxTypes} + g_{\mathrm{tab}} + w + \lfloor \log_2 p \rfloor + 1\bigr)^4 + \ell + 1\Bigr),
--   $$
--
--   with $U(0^\ell) = 1$, and for every input tape $D : \mathbb{N} \to \{0,1\}^w$, outer bundle assignment $\zeta$, and sequence of $m$ valid `(H2)` cells (pairwise distinct cell identifiers $< 2^w$, internal-bundle fanout $\le 2$, internal widths $\le M_W$, and valid attachment descriptors) whose concatenated packet stream has length $\le N_{\mathrm{pkt}}$, evaluating $U$ on the zero-padded packed bitstring equals the product of the $m$ cell values at $\zeta$:
--
--   $$
--   U\bigl(\mathrm{packList}(\mathrm{allPkts})\bigr) \;=\; \prod_{r=0}^{m-1} \sum_{\mathrm{intA}} \left(\prod_{q} \mathrm{tableOf}(D, v_{r,q}, x_{r,q})\bigl(\mathrm{origWire}_{r,q}(\mathrm{intA}, \zeta)\bigr)\right)\!\left(\prod_{a} \mathrm{auxTable}(\mathrm{aux}_{r,a})\bigl(\mathrm{auxWire}_{r,a}(\mathrm{intA}, \zeta)\bigr)\right).
--   $$
--
--   This result formalizes the polynomial-volume multi-cell evaluator $U_\ell$ in Section 8 of the $\omega \ge 9/4$ proof (Theorem 8.2, Step 2): because $U_\ell$ has trivalent volume polynomial in the chunk length $\ell$ and host/auxiliary parameters, Theorem 7.1 (`network_compression`) compresses its $j$-th tensor power into a near-linear-volume network $\mathcal{B}$, allowing the universal single-clock RAM simulator to evaluate all compressed cells in sublinear time.
--
--   **Formalization Note:** Each packet encodes $10$ words of $w$ bits (`mkPkt` types $1$–$6$: original vertex header, root $D$-bucket rows, auxiliary occurrence, internal-bundle attachment, sub-word outer-bundle slice carrying $\zeta$ bits, and internal-bundle declaration), packed least-significant-bit first into $\mathrm{Fin}\,\ell \to \mathrm{Bool}$ via `packList`.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Section 8 (Step 2: Packetized multi-cell evaluator `U_ℓ` and polynomial volume bound):**
Given the fixed degree-`≤ 3` bucketed host graph, its root fixed-wiring trivalent template +
row-table Boolean circuit (`circ_tab`), its constant non-root trivalent `TensorNet`s, and the
fixed dictionary of `numAuxTypes` trivalent auxiliary `TensorNet`s (`auxNet`), there exists a
chunk evaluator `U : (Fin ℓ → Bool) → ZMod p` on `N_pkt := ℓ / (10 * w)` fixed-size 10-word
packets such that:
1. `netVol (ZMod p) U` is bounded by `C_ce * ((N_pkt + 1)^3 * K_sz^4 + ℓ + 1)` where `C_ce` is an
   absolute constant independent of `p, w, ℓ, ρ, δ`;
2. `U (fun _ => false) = 1`;
3. For any tape `D`, any outer bundle assignment `ζ`, and any list of `m` valid cells (meeting
   the `(H2)` consistency, internal-bundle fanout `≤ 2`, and field bounds) whose concatenated
   packet stream has length `≤ N_pkt`, `U` evaluated on the zero-padded packed bitstring equals
   the product of the `m` cell values at `ζ`. -/
theorem speedup_cell_eval :
    ∃ C_ce : ℕ, 1 ≤ C_ce ∧
      ∀ (p : ℕ) [Fact (Nat.Prime p)]
        (w ℓ s_exp ν R : ℕ) (hw : 4 ≤ w),
        10 * w ≤ ℓ → s_exp < ν → 1 ≤ R → R ≤ 2 ^ w →
        let S : ℕ := 2 ^ s_exp
        let μ : ℕ := ν - s_exp
        μ ≤ w → S < 2 ^ w →
        ∀ (H numEdges u : ℕ) (hH_pos : 1 ≤ H)
          (localDeg : Fin H → ℕ)
          (localPort : ∀ v : Fin H, Fin (localDeg v) → Σ _e : Fin numEdges, Fin u × Bool)
          (tableOf : (ℕ → BitVec w) → ∀ v : Fin H,
            (Fin μ → Bool) → (Fin (localDeg v) → Bool) → ZMod p),
          (∀ v : Fin H, localDeg v ≤ 3 * u) →
          (∀ v : Fin H, Function.Injective (localPort v)) →
          H < 2 ^ w → numEdges < 2 ^ w → u < 2 ^ w →
          -- Root (`v = 0`) fixed-wiring trivalent template + row-table circuit
          let v0 : Fin H := ⟨0, hH_pos⟩
          ∀ (numPos0 nV_r nE_r : ℕ)
            (deg_r : Fin nV_r → ℕ)
            (wire_r : ∀ i : Fin nV_r, Fin (deg_r i) → Fin nE_r ⊕ Fin (localDeg v0))
            (hdeg_r : ∀ i : Fin nV_r, deg_r i ≤ 3)
            (hint_r : ∀ e : Fin nE_r,
              (Finset.univ.filter fun vp : Σ i : Fin nV_r, Fin (deg_r i) =>
                wire_r vp.1 vp.2 = Sum.inl e).card ≤ 2)
            (hext_r : ∀ b : Fin (localDeg v0),
              (Finset.univ.filter fun vp : Σ i : Fin nV_r, Fin (deg_r i) =>
                wire_r vp.1 vp.2 = Sum.inr b).card ≤ 1)
            (posOf : Fin nV_r → Fin numPos0)
            (rowOf : Fin nV_r → Fin S)
            (g_tab : ℕ)
            (in1 in2 : Fin g_tab → ℕ)
            (hin1 : ∀ i : Fin g_tab, in1 i < (Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + i.1)
            (hin2 : ∀ i : Fin g_tab, in2 i < (Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + i.1)
            (gateFn : Fin g_tab → Bool → Bool → Bool)
            (tabOut : Fin ((Nat.clog 2 (numPos0 + 1) + ν + w + 3) + 1 + g_tab)),
            (let nP := Nat.clog 2 (numPos0 + 1)
             let ℓ_tab := nP + ν + w + 3
             let circEval : (Fin ℓ_tab → Bool) → Fin (ℓ_tab + 1 + g_tab) → Bool := fun inp =>
               Fin.foldl g_tab
                 (fun wv i =>
                   Function.update wv ⟨ℓ_tab + 1 + i.1, by omega⟩
                     (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                               (wv ⟨in2 i, by have := hin2 i; omega⟩)))
                 (fun j => if h : j.1 < ℓ_tab then inp ⟨j.1, h⟩ else false)
             ∀ (D : ℕ → BitVec w) (x_hi : Fin μ → Bool),
               let D_bkt : Fin S → BitVec w := fun r =>
                 if bitsToNat x_hi * S + r.1 < R then D (bitsToNat x_hi * S + r.1) else 0
               let rootTab : ∀ i : Fin nV_r, (Fin (deg_r i) → Bool) → ZMod p := fun i a =>
                 let inp : Fin ℓ_tab → Bool := fun j =>
                   if _h1 : j.1 < nP then Nat.testBit (posOf i).1 j.1
                   else if h2 : j.1 < nP + s_exp then Nat.testBit (rowOf i).1 (j.1 - nP)
                   else if h3 : j.1 < nP + ν then x_hi ⟨j.1 - (nP + s_exp), by omega⟩
                   else if _h4 : j.1 < nP + ν + w then (D_bkt (rowOf i)).getLsbD (j.1 - (nP + ν))
                   else
                     let q := j.1 - (nP + ν + w)
                     if hq : q < deg_r i then a ⟨q, hq⟩ else false
                 if circEval inp tabOut then (1 : ZMod p) else 0
               ({ numVerts := nV_r
                  numIntEdges := nE_r
                  deg := deg_r
                  wire := wire_r
                  int_deg_le_two := hint_r
                  ext_deg_le_one := hext_r
                  table := rootTab } : TensorNet (ZMod p) (localDeg v0)).eval =
                 tableOf D v0 x_hi) →
            -- Non-root (`v ≠ 0`) constant trivalent `TensorNet`s
            ∀ (nonRootNet : ∀ (v : Fin H), v.1 ≠ 0 → TensorNet (ZMod p) (localDeg v)),
              (∀ v hv, (nonRootNet v hv).isTrivalent ∧
                (nonRootNet v hv).numVerts ≤ 2 * u ∧
                (nonRootNet v hv).numIntEdges = 0 ∧
                ∀ (D : ℕ → BitVec w) (x_hi : Fin μ → Bool),
                  (nonRootNet v hv).eval = tableOf D v x_hi) →
              -- Fixed auxiliary table dictionary with trivalent realizations
              ∀ (numAuxTypes M_auxV M_auxE M_auxArity M_W : ℕ)
                (auxArity : Fin numAuxTypes → ℕ)
                (auxTable : (a : Fin numAuxTypes) → (Fin (auxArity a) → Bool) → ZMod p)
                (auxNet : ∀ a : Fin numAuxTypes, TensorNet (ZMod p) (auxArity a)),
                numAuxTypes < 2 ^ w →
                M_auxArity < 2 ^ w →
                1 ≤ M_W → M_W < 2 ^ w →
                (∀ a : Fin numAuxTypes,
                  (auxNet a).isTrivalent ∧
                  (auxNet a).eval = auxTable a ∧
                  (auxNet a).numVerts ≤ M_auxV ∧
                  (auxNet a).numIntEdges ≤ M_auxE ∧
                  auxArity a ≤ M_auxArity) →
                -- Chunk packet encoding definitions
                let N_pkt : ℕ := ℓ / (10 * w)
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
                ∃ U : (Fin ℓ → Bool) → ZMod p,
                  -- (1) Polynomial trivalent volume bound
                  netVol (ZMod p) U ≤
                    C_ce * ((N_pkt + 1) ^ 3 *
                      (max nV_r (max (2 * u) M_auxV) + max nE_r M_auxE +
                       max (3 * u) M_auxArity + M_W + H + S + numAuxTypes +
                       g_tab + w + Nat.log2 p + 1) ^ 4 + ℓ + 1) ∧
                  -- (2) All-zero chunk evaluates to 1
                  U (fun _ => false) = 1 ∧
                  -- (3) Exact multi-cell chunk evaluation
                  ∀ (D : ℕ → BitVec w)
                    (numOuter : ℕ) (outerW : Fin numOuter → ℕ)
                    (ζ : (b : Fin numOuter) → Fin (outerW b) → Bool)
                    (m : ℕ)
                    (cellId : Fin m → ℕ)
                    (nO nA nI nT : Fin m → ℕ)
                    (origs : (r : Fin m) → Fin (nO r) → Fin H × (Fin μ → Bool))
                    (auxs : (r : Fin m) → Fin (nA r) → Fin numAuxTypes)
                    (intW : (r : Fin m) → Fin (nI r) → ℕ)
                    (att : (r : Fin m) → Fin (nT r) → Fin 7 → ℕ)
                    (origWire : (r : Fin m) → (q : Fin (nO r)) → Fin (localDeg (origs r q).1) →
                      (Σ b : Fin (nI r), Fin (intW r b)) ⊕
                      (Σ b : Fin numOuter, Fin (outerW b)))
                    (auxWire : (r : Fin m) → (a : Fin (nA r)) → Fin (auxArity (auxs r a)) →
                      (Σ b : Fin (nI r), Fin (intW r b)) ⊕
                      (Σ b : Fin numOuter, Fin (outerW b))),
                    Function.Injective cellId →
                    (∀ r : Fin m, cellId r < 2 ^ w) →
                    (∀ b : Fin numOuter, outerW b < 2 ^ w) →
                    (∀ r : Fin m,
                      nO r < 2 ^ w ∧ nA r < 2 ^ w ∧ nI r < 2 ^ w ∧ nT r < 2 ^ w ∧
                      (∀ b : Fin (nI r), intW r b ≤ M_W) ∧
                      (∀ b : Fin (nI r),
                        (Finset.univ.filter fun j : Fin (nT r) =>
                          att r j 5 = 0 ∧ att r j 6 = b.1).card ≤ 2) ∧
                      (∀ j : Fin (nT r),
                        att r j 0 ≤ 1 ∧
                        (att r j 0 = 0 → att r j 1 < nO r ∧ att r j 2 < numEdges ∧ att r j 3 ≤ 1) ∧
                        (att r j 0 = 1 → att r j 1 < nA r) ∧
                        att r j 5 ≤ 1 ∧
                        (att r j 5 = 0 → att r j 6 < nI r) ∧
                        (att r j 5 = 1 → att r j 6 < numOuter) ∧
                        (att r j 4 + (if h : att r j 5 = 1 ∧ att r j 6 < numOuter
                          then outerW ⟨att r j 6, h.2⟩ else M_W) < 2 ^ w)) ∧
                      (∀ (q : Fin (nO r)) (p' : Fin (localDeg (origs r q).1)),
                        let info := localPort (origs r q).1 p'
                        ∃ j : Fin (nT r),
                          att r j 0 = 0 ∧ att r j 1 = q.1 ∧
                          att r j 2 = info.1.1 ∧
                          att r j 3 = (if info.2.2 then 1 else 0) ∧
                          att r j 4 ≤ info.2.1.1 ∧
                          match origWire r q p' with
                          | Sum.inl ⟨b, off⟩ =>
                              att r j 5 = 0 ∧ att r j 6 = b.1 ∧ info.2.1.1 = att r j 4 + off.1
                          | Sum.inr ⟨b, off⟩ =>
                              att r j 5 = 1 ∧ att r j 6 = b.1 ∧ info.2.1.1 = att r j 4 + off.1) ∧
                      (∀ (q : Fin (nO r)) (p' : Fin (localDeg (origs r q).1)) (j : Fin (nT r)),
                        let info := localPort (origs r q).1 p'
                        att r j 0 = 0 → att r j 1 = q.1 →
                        att r j 2 = info.1.1 →
                        att r j 3 = (if info.2.2 then 1 else 0) →
                        ∀ (hlo : att r j 4 ≤ info.2.1.1),
                        (∀ (_h0 : att r j 5 = 0) (hlt : att r j 6 < nI r)
                           (hhi : info.2.1.1 < att r j 4 + intW r ⟨att r j 6, hlt⟩),
                          origWire r q p' =
                            Sum.inl ⟨⟨att r j 6, hlt⟩, ⟨info.2.1.1 - att r j 4, by omega⟩⟩) ∧
                        (∀ (_h1 : att r j 5 = 1) (hlt : att r j 6 < numOuter)
                           (hhi : info.2.1.1 < att r j 4 + outerW ⟨att r j 6, hlt⟩),
                          origWire r q p' =
                            Sum.inr ⟨⟨att r j 6, hlt⟩, ⟨info.2.1.1 - att r j 4, by omega⟩⟩)) ∧
                      (∀ (a : Fin (nA r)) (p' : Fin (auxArity (auxs r a))),
                        ∃ j : Fin (nT r),
                          att r j 0 = 1 ∧ att r j 1 = a.1 ∧ att r j 4 ≤ p'.1 ∧
                          match auxWire r a p' with
                          | Sum.inl ⟨b, off⟩ =>
                              att r j 5 = 0 ∧ att r j 6 = b.1 ∧ p'.1 = att r j 4 + off.1
                          | Sum.inr ⟨b, off⟩ =>
                              att r j 5 = 1 ∧ att r j 6 = b.1 ∧ p'.1 = att r j 4 + off.1) ∧
                      (∀ (a : Fin (nA r)) (p' : Fin (auxArity (auxs r a))) (j : Fin (nT r)),
                        att r j 0 = 1 → att r j 1 = a.1 →
                        ∀ (hlo : att r j 4 ≤ p'.1),
                        (∀ (_h0 : att r j 5 = 0) (hlt : att r j 6 < nI r)
                           (hhi : p'.1 < att r j 4 + intW r ⟨att r j 6, hlt⟩),
                          auxWire r a p' =
                            Sum.inl ⟨⟨att r j 6, hlt⟩, ⟨p'.1 - att r j 4, by omega⟩⟩) ∧
                        (∀ (_h1 : att r j 5 = 1) (hlt : att r j 6 < numOuter)
                           (hhi : p'.1 < att r j 4 + outerW ⟨att r j 6, hlt⟩),
                          auxWire r a p' =
                            Sum.inr ⟨⟨att r j 6, hlt⟩, ⟨p'.1 - att r j 4, by omega⟩⟩))) →
                    let cellPkts : Fin m → List (Fin 10 → BitVec w) := fun r =>
                      ((List.ofFn fun q : Fin (nO r) =>
                        let vx := origs r q
                        let hasD : Bool := decide (vx.1.1 = 0 ∧ bitsToNat vx.2 * S < R)
                        mkPkt 1 (cellId r) q.1 vx.1.1 (bitsToNat vx.2) (if hasD then 1 else 0) 0 0 0 ::
                          if hasD then
                            List.ofFn fun row : Fin S =>
                              mkPkt 2 0 0 0 0 0 0 0
                                (if bitsToNat vx.2 * S + row.1 < R
                                 then D (bitsToNat vx.2 * S + row.1) else 0)
                          else []).flatten) ++
                      (List.ofFn fun a : Fin (nA r) =>
                        mkPkt 3 (cellId r) a.1 (auxs r a).1 0 0 0 0 0) ++
                      (List.ofFn fun b : Fin (nI r) =>
                        mkPkt 6 (cellId r) b.1 (intW r b) 0 0 0 0 0) ++
                      ((List.ofFn fun j : Fin (nT r) =>
                        if att r j 5 = 0 then
                          let b := att r j 6
                          let iw := if hb : b < nI r then intW r ⟨b, hb⟩ else 0
                          [mkPkt 4 (cellId r) (att r j 0) (att r j 1) (att r j 2)
                            (att r j 3) (att r j 4) b (BitVec.ofNat w iw)]
                        else
                          let b := att r j 6
                          let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0
                          let numSub := (aw + w - 1) / w
                          List.ofFn fun s : Fin numSub =>
                            let subLen := min w (aw - s.1 * w)
                            let ζWord : BitVec w := BitVec.ofNat w
                              (∑ off : Fin subLen,
                                if hb : b < numOuter then
                                  if hoff : s.1 * w + off.1 < outerW ⟨b, hb⟩ then
                                    if ζ ⟨b, hb⟩ ⟨s.1 * w + off.1, hoff⟩ then 2 ^ off.1 else 0
                                  else 0
                                else 0)
                            mkPkt 5 (cellId r) (att r j 0) (att r j 1) (att r j 2)
                              (att r j 3) (att r j 4 + s.1 * w) subLen ζWord).flatten)
                    let allPkts : List (Fin 10 → BitVec w) := (List.ofFn cellPkts).flatten
                    allPkts.length ≤ N_pkt →
                    U (packList allPkts) =
                      ∏ r : Fin m,
                        ∑ intA : (b : Fin (nI r)) → Fin (intW r b) → Bool,
                          (∏ q : Fin (nO r),
                            let vx := origs r q
                            tableOf D vx.1 vx.2 fun p' =>
                              match origWire r q p' with
                              | Sum.inl ⟨b, off⟩ => intA b off
                              | Sum.inr ⟨b, off⟩ => ζ b off) *
                          (∏ a : Fin (nA r),
                            auxTable (auxs r a) fun p' =>
                              match auxWire r a p' with
                              | Sum.inl ⟨b, off⟩ => intA b off
                              | Sum.inr ⟨b, off⟩ => ζ b off) := by
  sorry

end SimpleOmega94
