-- Prove2me | Theorems.hex_6d.hex_a7.Thm_SimpleOmega94_speedup_bucketing
-- name    : SimpleOmega94.speedup_bucketing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T15:05:26.901675+00:00
-- url     : https://prove2.me/theorems/6da7cdd5-d767-599f-8c23-519343399585
-- title:
--   Trace-network bucketing onto a degree-3 binary-tree host (Section 8, Step 1)
-- statement:
--   **Section 8 — Step 1 (Trace-Network Bucketing onto a Degree-$\le 3$ Binary-Tree Host):**
--
--   Let $p$ be a prime, $w \ge 1$ a word size, $\mathrm{prog}$ a nondeterministic $w$-bit word-RAM program, $T, R \ge 1$ with $R \le 2^w$, $\nu := \lceil \log_2(R + 2T + 1)\rceil$, $s_{\mathrm{exp}} < \nu$ ($S := 2^{s_{\mathrm{exp}}}$, $\mu := \nu - s_{\mathrm{exp}}$), and $u_{\mathrm{unit}} \ge 1$ a bundle-width divisibility unit.
--
--   There exist a universal constant $C_{\mathrm{bkt}} \ge 1$ and a $D$-independent XOR-shifted masked host graph on $H$ positions ($1 \le H \le C_{\mathrm{bkt}}(\mu + 1)$) and $E$ edges ($H \le E \le C_{\mathrm{bkt}}(\mu + 1)$) of uniform bundle width $u$ ($u_{\mathrm{unit}} \mid u$, $1 \le u \le C_{\mathrm{bkt}}(|\mathrm{prog}| + 1)S(w + \nu + 1)^4 + 2 u_{\mathrm{unit}}$), maximum host degree $\le 3$, local degree $\le 3u$, and injective port incidence, together with bucketed tables $\mathrm{tableOf}(D)$ such that:
--
--   1. **Exact value preservation:** For every initial memory tape $D$ supported on $\{0, \dots, R - 1\}$, the closed masked network over $\mathbb{F}_p$ evaluates to the exact step-bounded acceptance count:
--      \[
--        \operatorname{val}\bigl(M_{\mathrm{bkt}}(D)\bigr) \;=\; Z_{\mathrm{prog}, T}(D) \;\in\; \mathbb{F}_p.
--      \]
--   2. **Root trivalent template and row-table circuit:** At the root position $v_0 = 0$, $\mathrm{tableOf}(D, v_0, x_{\mathrm{hi}})$ is realized by a fixed-wiring trivalent $\mathbb{F}_p$-network on $\le C_{\mathrm{bkt}}(|\mathrm{prog}| + 1)S(w + \nu + 1)^4$ vertices and internal edges whose $\{0, 1\}$-valued vertex tables are computed by a single fan-in-$2$ Boolean circuit of size $\le C_{\mathrm{bkt}}(|\mathrm{prog}| + 1)^2(w + \nu + 1)^8$ from the bucket's $S$ memory words $D[x_{\mathrm{hi}} S + r]$ and local port bits.
--   3. **Non-root constant trivalent tables:** Every non-root position $v \neq 0$ has a $(D, x_{\mathrm{hi}})$-independent trivalent $\{0, 1\}$-network of $\le 2u$ vertices and $0$ internal edges realizing $\mathrm{tableOf}(D, v, x_{\mathrm{hi}})$.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Section 8 (Step 1: Bucketing the trace network onto a degree-`≤ 3` binary-tree host):**
Given a `w`-bit word-RAM program `prog`, step bound `T`, input length `R ≤ 2^w`, bucket exponent
`s_exp < ν := Nat.clog 2 (R + 2 * T + 1)` (`S = 2^s_exp`, `μ = ν - s_exp`, `N_b = 2^μ`), and
width divisibility unit `u_unit ≥ 1`, produces a `D`-independent degree-`≤ 3` binary-tree host
graph on `H ≤ C_bkt * (μ + 1)` positions and `numEdges ≥ H` edges of uniform bundle width `u`
(`u_unit ∣ u`, `B = 3 * u`), together with:
1. Bucketed tables `tableOf D` whose closed `MaskedNet (ZMod p)` value equals
   `ramAcceptCount p prog T D` for every `D` supported on `0 .. R - 1`;
2. At the root (`v = 0`), a fixed-wiring trivalent `TensorNet` template `(nV_r, nE_r, deg_r, wire_r)`
   whose vertex tables are `{0, 1}`-valued and computed directly by a fan-in-2 Boolean circuit of
   size `≤ C_bkt * (prog.length + 1)^2 * (w + ν + 1)^8` from `(posOf i, (rowOf i, x_hi), D_bkt (rowOf i), a)`;
3. At every non-root position (`v ≠ 0`), a `D`- and `x_hi`-independent trivalent `TensorNet`
   with `≤ 2 * u` vertices, `0` internal edges, and `{0, 1}`-valued tables realizing `tableOf D v x_hi`. -/
theorem speedup_bucketing :
    ∃ C_bkt : ℕ, 1 ≤ C_bkt ∧
      ∀ (p : ℕ) [Fact (Nat.Prime p)] (w : ℕ) (prog : RAMProgram)
        (T R s_exp u_unit : ℕ),
        1 ≤ w → 1 ≤ T → 1 ≤ R → R ≤ 2 ^ w →
        let ν : ℕ := Nat.clog 2 (R + 2 * T + 1)
        s_exp < ν → 1 ≤ u_unit →
        let S : ℕ := 2 ^ s_exp
        let μ : ℕ := ν - s_exp
        ∃ (H numEdges u : ℕ)
          (hH_pos : 1 ≤ H)
          (src dst : Fin numEdges → Fin H)
          (shift : Fin numEdges → (Fin μ → Bool))
          (localDeg : Fin H → ℕ)
          (localPort : ∀ v : Fin H, Fin (localDeg v) → Σ _e : Fin numEdges, Fin u × Bool)
          (localPort_valid : ∀ v p',
            let info := localPort v p'
            (info.2.2 = false → src info.1 = v) ∧ (info.2.2 = true → dst info.1 = v))
          (tableOf : (ℕ → BitVec w) → ∀ v : Fin H,
            (Fin μ → Bool) → (Fin (localDeg v) → Bool) → ZMod p),
          -- Host-graph structural bounds
          H ≤ C_bkt * (μ + 1) ∧
          H ≤ numEdges ∧
          numEdges ≤ C_bkt * (μ + 1) ∧
          1 ≤ u ∧
          u_unit ∣ u ∧
          u ≤ C_bkt * (prog.length + 1) * S * (w + ν + 1) ^ 4 + 2 * u_unit ∧
          (∀ v : Fin H,
            (Finset.univ.filter (fun e => src e = v)).card +
            (Finset.univ.filter (fun e => dst e = v)).card ≤ 3) ∧
          (∀ v : Fin H, localDeg v ≤ 3 * u) ∧
          (∀ v : Fin H, Function.Injective (localPort v)) ∧
          -- Exact value preservation for every `D` supported on `0 .. R - 1`
          (∀ (D : ℕ → BitVec w), (∀ a, R ≤ a → D a = 0) →
            ({ mu := μ
               numPos := H
               numEdges := numEdges
               src := src
               dst := dst
               shift := shift
               width := fun _ => u
               localDeg := localDeg
               localPort := localPort
               localPort_valid := localPort_valid
               table := tableOf D } : MaskedNet (ZMod p)).value =
              ramAcceptCount p prog T D) ∧
          -- Root (`v = 0`) fixed-wiring trivalent template + row-table circuit
          (let v0 : Fin H := ⟨0, hH_pos⟩
           ∃ (numPos0 nV_r nE_r : ℕ)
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
             numPos0 ≤ C_bkt * (prog.length + 1) * (w + ν + 1) ^ 4 ∧
             nV_r ≤ C_bkt * (prog.length + 1) * S * (w + ν + 1) ^ 4 ∧
             nE_r ≤ C_bkt * (prog.length + 1) * S * (w + ν + 1) ^ 4 ∧
             g_tab ≤ C_bkt * (prog.length + 1) ^ 2 * (w + ν + 1) ^ 8 ∧
             let nP := Nat.clog 2 (numPos0 + 1)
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
                   if h1 : j.1 < nP then Nat.testBit (posOf i).1 j.1
                   else if h2 : j.1 < nP + s_exp then Nat.testBit (rowOf i).1 (j.1 - nP)
                   else if h3 : j.1 < nP + ν then x_hi ⟨j.1 - (nP + s_exp), by omega⟩
                   else if h4 : j.1 < nP + ν + w then (D_bkt (rowOf i)).getLsbD (j.1 - (nP + ν))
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
                 tableOf D v0 x_hi) ∧
          -- Non-root (`v ≠ 0`) constant trivalent `TensorNet`s
          (∀ (v : Fin H) (_hv : v.1 ≠ 0),
            ∃ Nv : TensorNet (ZMod p) (localDeg v),
              Nv.isTrivalent ∧
              Nv.numVerts ≤ 2 * u ∧
              Nv.numIntEdges = 0 ∧
              (∀ i a, Nv.table i a = 0 ∨ Nv.table i a = 1) ∧
              ∀ (D : ℕ → BitVec w) (x_hi : Fin μ → Bool),
                Nv.eval = tableOf D v x_hi) := by
  sorry

end SimpleOmega94
