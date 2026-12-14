-- Prove2me | Theorems.hex_93.hex_c5.Thm_SimpleOmega94_six_sites_gadget
-- name    : SimpleOmega94.six_sites_gadget
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T12:29:18.107385+00:00
-- url     : https://prove2.me/theorems/93c59c17-6fba-5b55-809f-2d10182d5d49
-- title:
--   Six-sites wire-halving gadget (Lemma 7.2)
-- statement:
--   On six sites $\{A, B, C, D, M, N\}$ arranged in the $3 \times 3$ lower-triangular diagram with rows $\{A\}$, $\{N, D\}$, $\{C, M, B\}$ and columns $\{A, N, C\}$, $\{D, M\}$, $\{B\}$, let $E_{\mathrm{perm}}$ be the eight permitted pairs lying in a common row or column (four row pairs $ND, CM, CB, MB$ and four column pairs $AN, AC, NC, DM$).
--
--   Assuming unique midpoints for prices on finite site tuples over a field $k$, prove the six-sites wire-halving lemma (Lemma 7.2): there exist $b_* \ge 1$, $\lambda \in (0, 2)$, a finite index set $\Gamma_{\mathrm{gad}}$ (`numGad` $\ge 1$), bundle-count profiles $\mathrm{bundles}(\gamma, e) \in \mathbb{N}$ ($\gamma \in \Gamma_{\mathrm{gad}}, e \in E_{\mathrm{perm}}$) satisfying
--   \[
--     \sum_{e \in E_{\mathrm{perm}}} \mathrm{bundles}(\gamma, e) \;\le\; 2 \lambda b_*
--   \]
--   (so either the four row edges or the four column edges use at most $\lambda b_* < 2 b_*$ bundles), and a constant $C_{\mathrm{loc}}$ such that for every $z \ge 1$, the crossed pair of wire bundles $E_{AB}(2^{b_* z}) \otimes E_{CD}(2^{b_* z})$ decomposes over $k$ as
--   \[
--     \sum_{\gamma \in \Gamma_{\mathrm{gad}}} \operatorname{val}(G_{z, \gamma}),
--   \]
--   where each $G_{z, \gamma}$ is a $k$-network on the eight edge bundles of $E_{\mathrm{perm}}$ of widths $\mathrm{bundles}(\gamma, e) \cdot z$ whose six local site tables each have trivalent network volume at most $C_{\mathrm{loc}} z^2$.
--
--   This is Bridge 1's atomic wire-shrinking gadget: contracting either the rows or the columns turns $2 b_*$ input bundles into at most $\lambda b_* < 2 b_*$ output bundles, driving the geometric wire-width contraction in Proposition 7.4.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.2 (Six sites wire-halving gadget):**
On six sites `Fin 6` (`0 = A, 1 = B, 2 = C, 3 = D, 4 = M, 5 = N`) with the 8 permitted
row/column edges `E_perm` (`ND, CM, CB, MB` in rows and `AN, AC, NC, DM` in columns),
assuming unique midpoints for `Price.dist`, over any field `k` there exist `b_* > 0`,
`λ ∈ (0, 2)`, a finite index set `Fin numGad` (`numGad > 0`), bundle profiles
`bundles : Fin numGad → Fin 8 → ℕ` of total width `≤ 2 λ b_*` (hence leaving `≤ λ b_* < 2 b_*`
bundles on contracting either the 4 row edges or the 4 column edges), and a constant `C_loc`
such that for every `z ≥ 1`, `E_{AB}(2^{b_* z}) ⊗ E_{CD}(2^{b_* z})` decomposes as
`∑ γ, val(G_{z, γ})` using `bundles γ e * z` bits on each edge `e ∈ E_perm`, where every
local site tensor has trivalent network volume at most `C_loc * z ^ 2`. -/
theorem six_sites_gadget (k : Type) [Field k]
    (hUniqueMid : ∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
      (a b z z' : Fin d),
      0 < P.dist a b →
      P.dist a z = (1 / 2) * P.dist a b →
      P.dist z b = (1 / 2) * P.dist a b →
      P.dist a z' = (1 / 2) * P.dist a b →
      P.dist z' b = (1 / 2) * P.dist a b →
      P.dist z z' = 0) :
    ∃ (b_star : ℕ) (lam : ℝ) (numGad : ℕ)
      (bundles : Fin numGad → Fin 8 → ℕ) (C_loc : ℕ),
      0 < b_star ∧
      0 < lam ∧ lam < 2 ∧
      0 < numGad ∧
      (∀ γ : Fin numGad,
        (∑ e : Fin 8, (bundles γ e : ℝ)) ≤ 2 * lam * (b_star : ℝ)) ∧
      (∀ γ : Fin numGad,
        (∑ i : Fin 4, (bundles γ (Fin.castAdd 4 i) : ℝ)) ≤ lam * (b_star : ℝ) ∨
        (∑ i : Fin 4, (bundles γ (Fin.natAdd 4 i) : ℝ)) ≤ lam * (b_star : ℝ)) ∧
      ∀ (z : ℕ), 1 ≤ z →
        let E_perm : Fin 8 → Fin 6 × Fin 6 :=
          ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]
        let extBits (v : Fin 6) : ℕ := if v.1 < 4 then b_star * z else 0
        let edgeLen (γ : Fin numGad) (v : Fin 6) (e : Fin 8) : ℕ :=
          if (E_perm e).1 = v ∨ (E_perm e).2 = v then bundles γ e * z else 0
        let siteArity (γ : Fin numGad) (v : Fin 6) : ℕ :=
          extBits v +
            (edgeLen γ v 0 + (edgeLen γ v 1 + (edgeLen γ v 2 + (edgeLen γ v 3 +
              (edgeLen γ v 4 + (edgeLen γ v 5 + (edgeLen γ v 6 + edgeLen γ v 7)))))))
        ∃ locTab : (γ : Fin numGad) → (v : Fin 6) → (Fin (siteArity γ v) → Bool) → k,
          (∀ (xA xB xC xD : Fin (b_star * z) → Bool),
            (∑ γ : Fin numGad,
              ∑ wireBits : (e : Fin 8) → Fin (bundles γ e * z) → Bool,
                ∏ v : Fin 6,
                  let extVec : Fin (extBits v) → Bool := fun j =>
                    if h0 : v.1 = 0 then xA (j.cast (if_pos (h0.symm ▸ Nat.zero_lt_succ 3)))
                    else if h1 : v.1 = 1 then xB (j.cast (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
                    else if h2 : v.1 = 2 then xC (j.cast (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
                    else if h3 : v.1 = 3 then xD (j.cast (if_pos (h3.symm ▸ Nat.lt_succ_self 3)))
                    else false
                  let slice (e : Fin 8) : Fin (edgeLen γ v e) → Bool :=
                    if h : (E_perm e).1 = v ∨ (E_perm e).2 = v then
                      fun j => wireBits e (j.cast (if_pos h))
                    else
                      fun _ => false
                  locTab γ v
                    (Fin.append extVec
                      (Fin.append (slice 0)
                        (Fin.append (slice 1)
                          (Fin.append (slice 2)
                            (Fin.append (slice 3)
                              (Fin.append (slice 4)
                                (Fin.append (slice 5)
                                  (Fin.append (slice 6)
                                    (slice 7)))))))))) =
              if xA = xB ∧ xC = xD then (1 : k) else 0) ∧
          (∀ (γ : Fin numGad) (v : Fin 6),
            netVol k (locTab γ v) ≤ C_loc * z ^ 2) := by
  sorry

end SimpleOmega94
