-- Prove2me | Theorems.hex_c6.hex_fd.Thm_SimpleOmega94_compression_round0
-- name    : SimpleOmega94.compression_round0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T18:19:37.356073+00:00
-- url     : https://prove2.me/theorems/c6fd16a3-130c-549e-925e-ce6bbab24a9e
-- title:
--   Round-0 Balanced Binary Relay Tree and Dyadic Interval Stacking
-- statement:
--   Let $K$ be a field, $m, B_{\mathrm{in}} \ge 1$, and let $N : \mathrm{TensorNet}\,K\,n_{\mathrm{ext}}$ be a tensor network of size $N.\mathrm{size} \le m$ whose vertices all have degree $\le B_{\mathrm{in}}$. Set the initial dyadic target scale $T_0 := 2^{\lceil \log_2(2 B_{\mathrm{in}} + 1) \rceil + 2}$ and block replication count $B_0 := T_0 / 2$.
--
--   Then there exist a scalar factor $s_0 \in K$ (absorbing $0$-ary vertex tables and $0$-endpoint internal edges) and a loopless bundled network on $H_0 \le 32 m (\lfloor \log_2(B_{\mathrm{in}} + 1) \rfloor + 3)$ host positions and $E_0$ edges with symmetric adjacency `adj`, anchor indicators `isAnchor`, external wire maps `extWire`, repetition counts `rep`, and base-table tags `baseKind` (each referring either to an original vertex table $N.\mathrm{table}\,v_0$, a universal $3$-bundle relay split table `relaySplitTab K 0 wL wR`, or the constant-$1$ unary table) such that:
--
--   1. **Constant host degree and multigraph incidence:** Every host position has at most $12$ neighbors in `adj` and at most $12$ incident edges in `Fin E_0`, and every edge connects distinct adjacent positions.
--   2. **External anchors and uniform dyadic arity band:** Only anchors carry external wires, there are at most $2 n_{\mathrm{ext}}$ anchors (all external ports injective into $\mathrm{Fin}(B_0 n_{\mathrm{ext}})$), every anchor has external degree $B_0 / 2$ and total degree $B_0$, and every vertex $u \in \mathrm{Fin}\,H_0$ satisfies $1 \le \mathrm{rep}(u) \le B_0$ and
--      $$
--      \frac{T_0}{4} \;\le\; \deg_0(u) \;=\; \mathrm{rep}(u) \cdot \mathrm{baseDeg}(\mathrm{baseKind}(u)) \;\le\; \frac{T_0}{2}.
--      $$
--   3. **Exact tensor-power evaluation:** For every $x : \mathrm{Fin}(B_0 n_{\mathrm{ext}}) \to \{0,1\}$,
--      $$
--      s_0^{B_0} \sum_{\mathrm{assign}} \prod_{u \in \mathrm{Fin}\,H_0} \bigl(\mathrm{baseTab}(\mathrm{baseKind}(u))\bigr)^{\otimes \mathrm{rep}(u)}\!\bigl(\mathrm{ports}(u, x, \mathrm{assign})\bigr) \;=\; \bigl(N.\mathrm{eval}\bigr)^{\otimes B_0}(x).
--      $$
--
--   This theorem formalizes the Round-$0$ preprocessing step in the proof of Proposition 7.6 / Theorem 7.1 (`network_compression`): it converts an arbitrary bounded-arity input tensor network $N$ into a constant-degree, loopless, dyadically arity-concentrated network computing $N^{\otimes B_0}$ ready for iterative local arity concentration and halving rounds.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Round-0 balanced binary relay tree and dyadic interval stacking (`compression_round0`):**
Given any `N : TensorNet K nExt` with `N.size ≤ m` and `∀ v, N.deg v ≤ B_in`, sets
`T_0 := 2 ^ (Nat.clog 2 (2 * B_in + 1) + 2)`, `B_0 := T_0 / 2`, factors out 0-ary scalars and
0-endpoint internal edges into `s_0`, and builds a loopless degree-`≤ 12` network computing
`tensorPowFun B_0 N.eval` on `≤ 32 * m * (Nat.log 2 (B_in + 1) + 3)` positions with
`≤ 2 * nExt` identity anchors, every vertex of arity in `[T_0 / 4, T_0 / 2]` (and anchors of
external degree `B_0 / 2` and total degree `B_0`), and every table an explicit tensor power of
`relaySplitTab`, some `N.table v₀`, or `const1`. -/
theorem compression_round0 :
    let perm3 : Fin 6 → Equiv.Perm (Fin 3) :=
      ![Equiv.refl (Fin 3),
        Equiv.swap (1 : Fin 3) 2,
        Equiv.swap (0 : Fin 3) 1,
        (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2),
        (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2),
        Equiv.swap (0 : Fin 3) 2]
    let relaySplitTab (K : Type) [Field K] (ord : Fin 6) (wL wR : ℕ) :
        (Fin (2 * (wL + wR)) → Bool) → K := fun y =>
      let bW : Fin 3 → ℕ := ![wL + wR, wL, wR]
      let off (k : Fin 3) : ℕ :=
        ∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 ord k').1 < (perm3 ord k).1), bW k'
      if (∀ j : Fin wL,
            ∃ (h0 : off 0 + j.1 < 2 * (wL + wR)) (h1 : off 1 + j.1 < 2 * (wL + wR)),
              y ⟨off 0 + j.1, h0⟩ = y ⟨off 1 + j.1, h1⟩) ∧
         (∀ j : Fin wR,
            ∃ (h0 : off 0 + wL + j.1 < 2 * (wL + wR)) (h2 : off 2 + j.1 < 2 * (wL + wR)),
              y ⟨off 0 + wL + j.1, h0⟩ = y ⟨off 2 + j.1, h2⟩)
      then 1 else 0
    ∀ (K : Type) [Field K] (nExt m B_in : ℕ),
      1 ≤ m → 1 ≤ B_in →
      ∀ (N : TensorNet K nExt),
        N.size ≤ m →
        (∀ v : Fin N.numVerts, N.deg v ≤ B_in) →
        let T_0 : ℕ := 2 ^ (Nat.clog 2 (2 * B_in + 1) + 2)
        let B_0 : ℕ := T_0 / 2
        let baseDeg (k : Fin N.numVerts ⊕ (ℕ × ℕ) ⊕ Unit) : ℕ :=
          match k with
          | Sum.inl v₀ => N.deg v₀
          | Sum.inr (Sum.inl (wL, wR)) => 2 * (wL + wR)
          | Sum.inr (Sum.inr ()) => 1
        let baseTab : ∀ k : Fin N.numVerts ⊕ (ℕ × ℕ) ⊕ Unit, (Fin (baseDeg k) → Bool) → K := fun k =>
          match k with
          | Sum.inl v₀ => N.table v₀
          | Sum.inr (Sum.inl (wL, wR)) => relaySplitTab K 0 wL wR
          | Sum.inr (Sum.inr ()) => fun _ => 1
        ∃ (s_0 : K) (H_0 E_0 : ℕ)
          (adj : Fin H_0 → Fin H_0 → Bool)
          (isAnchor : Fin H_0 → Bool)
          (extDeg : Fin H_0 → ℕ)
          (extWire : ∀ u : Fin H_0, Fin (extDeg u) → Fin (B_0 * nExt))
          (src dst : Fin E_0 → Fin H_0)
          (width : Fin E_0 → ℕ)
          (rep : Fin H_0 → ℕ)
          (baseKind : Fin H_0 → Fin N.numVerts ⊕ (ℕ × ℕ) ⊕ Unit)
          (portEquiv : ∀ u : Fin H_0,
            Fin (rep u * baseDeg (baseKind u)) ≃
              Fin (extDeg u) ⊕
              (Σ' (e : Fin E_0) (_ : src e = u), Fin (width e)) ⊕
              (Σ' (e : Fin E_0) (_ : dst e = u), Fin (width e))),
          let deg_0 (u : Fin H_0) : ℕ :=
            extDeg u +
            (∑ e ∈ Finset.univ.filter (fun e => src e = u), width e) +
            (∑ e ∈ Finset.univ.filter (fun e => dst e = u), width e)
          H_0 ≤ 32 * m * (Nat.log 2 (B_in + 1) + 3) ∧
          (∀ h₁ h₂, adj h₁ h₂ = adj h₂ h₁) ∧
          (∀ h₁, adj h₁ h₁ = false) ∧
          (∀ h₁, (Finset.univ.filter fun h₂ => adj h₁ h₂ = true).card ≤ 12) ∧
          (∀ h₁, (Finset.univ.filter fun e => src e = h₁).card +
                 (Finset.univ.filter fun e => dst e = h₁).card ≤ 12) ∧
          (∀ e, src e ≠ dst e ∧ adj (src e) (dst e) = true) ∧
          (∀ u₁ p₁ u₂ p₂, extWire u₁ p₁ = extWire u₂ p₂ →
            (⟨u₁, p₁⟩ : Σ u, Fin (extDeg u)) = ⟨u₂, p₂⟩) ∧
          (∀ u, isAnchor u = false → extDeg u = 0) ∧
          (Finset.univ.filter fun u => isAnchor u = true).card ≤ 2 * nExt ∧
          (∀ u, 1 ≤ rep u ∧ rep u ≤ B_0) ∧
          (∀ u, T_0 / 4 ≤ deg_0 u ∧ deg_0 u ≤ T_0 / 2) ∧
          (∀ u, isAnchor u = true → extDeg u = B_0 / 2 ∧ deg_0 u = B_0) ∧
          (∀ u, deg_0 u = rep u * baseDeg (baseKind u)) ∧
          (∀ x : Fin (B_0 * nExt) → Bool,
            s_0 ^ B_0 *
              (∑ assign : (e : Fin E_0) → Fin (width e) → Bool,
                ∏ u : Fin H_0,
                  tensorPowFun (rep u) (baseTab (baseKind u)) (fun q =>
                    match portEquiv u q with
                    | Sum.inl p => x (extWire u p)
                    | Sum.inr (Sum.inl ⟨e, _, b⟩) => assign e b
                    | Sum.inr (Sum.inr ⟨e, _, b⟩) => assign e b)) =
            tensorPowFun B_0 N.eval x) := by
  sorry

end SimpleOmega94
