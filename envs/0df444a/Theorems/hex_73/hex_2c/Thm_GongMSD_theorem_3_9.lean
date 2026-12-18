-- Prove2me | Theorems.hex_73.hex_2c.Thm_GongMSD_theorem_3_9
-- name    : GongMSD.theorem_3_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:13.719791+00:00
-- url     : https://prove2.me/theorems/732c9f1f-b983-5d0a-9be1-c85f8624acac
-- title:
--   Theorem 3.9 — the real-phase qudit gate $(-1)^{f(\gamma)}$ lies in exactly level $\max_{i\in\Gamma,c_i\ne0}\mathrm{wt}(i)$
-- statement:
--   Let $s\ge1$, $q=2^s$, $F=\mathbb F_q$. Let $\Gamma$ be the set of smallest representatives of the 2-cyclotomic cosets of $\{1,\dots,q-2\}$ modulo $q-1$ together with $q-1$, and $\ell_i$ the coset size (Eq. (22)). For every $c_0\in\mathbb F_2$, every family $(c_i)_{i\in\Gamma}$ with $c_i\in\mathbb F_{2^{\ell_i}}$ (i.e. $c_i^{2^{\ell_i}}=c_i$) and every $\mathbb F_2$-basis $B$ of $F$, the single-qudit real-phase gate $|\gamma\rangle\mapsto(-1)^{f(\gamma)}|\gamma\rangle$, $f(\gamma)=c_0+\sum_{i\in\Gamma}\mathrm{tr}_{\mathbb F_{2^{\ell_i}}/\mathbb F_2}(c_i\gamma^i)$, expanded as an $s$-qubit gate through $B$, lies in exactly the $D$-th level of the Clifford hierarchy, $D=\max_{i\in\Gamma,c_i\ne0}\mathrm{wt}(i)$ ($D=0$, the scalars, when all $c_i=0$).
--
--   Differences from the source:
--   - reading: $\Gamma$ = representatives of the 2-cyclotomic cosets modulo $q-1$ → smallest representatives of the cosets of $\{1,\dots,q-2\}$ together with $q-1$ as its own coset; reason: Eq. (21) has degree up to $q-1$ and $\gamma^{q-1}\neq\gamma^0$ at $\gamma=0$; only with $q-1$ separate does Eq. (26) represent every Boolean function, in particular the norm gate (Eq. (58), level $s$)
--   - encoding: exactly level $0$ (when only $c_0$ survives) → $\mathcal C_0=U(1)\cdot I$ and $\max\emptyset=0$; reason: boundary convention; the gate is $\pm I$
--   - encoding: $c_i\in\mathbb F_{2^{\ell_i}}$, $\mathrm{tr}_{\mathbb F_{2^{\ell_i}}/\mathbb F_2}$ → $c_i^{2^{\ell_i}}=c_i$ and $\sum_{j<\ell_i}x^{2^j}$ computed in $F$ (read as a bit); reason: the subfield and its trace, same values
--   - encoding: the qudit gate (basis independent, footnote 10) → its $s$-qubit expansion in every $\mathbb F_2$-basis $B$; reason: the paper defines the level through the expansion; stating it for all $B$ covers every choice
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Theorem 3.9, p. 21

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Theorem 3.9** (arXiv:2608.09727v1, p. 21). For `q = 2^s`, `s ≥ 1`, every `c₀ ∈ F_2` and every
coefficient family `(c_i)_{i ∈ Γ}` with `c_i ∈ F_{2^{ℓ_i}}`, the single-qudit real-phase gate
`|γ⟩ ↦ (-1)^{f(γ)}|γ⟩`, `f(γ) = c₀ + Σ_{i ∈ Γ} tr_{F_{2^{ℓ_i}}/F_2}(c_i γ^i)`, expanded in any
`F_2`-basis `B`, lies in exactly the `max_{i ∈ Γ, c_i ≠ 0} wt(i)`-th level (level `0` = scalars
when every `c_i = 0`). `Γ` contains `q - 1` as its own coset (reading). -/
theorem theorem_3_9 (s : ℕ) (hs : 1 ≤ s) (c₀ : ZMod 2) (c : ℕ → BinField s)
    (hc : ∀ i ∈ cosetReps s, c i ^ (2 ^ cosetSize s i) = c i)
    (B : Module.Basis (Fin s) (ZMod 2) (BinField s)) :
    InExactLevel
      (quditSignGate B fun γ =>
        toBit (algebraMap (ZMod 2) (BinField s) c₀ +
          ∑ i ∈ cosetReps s, trL (cosetSize s i) (c i * γ ^ i)))
      (((cosetReps s).filter fun i => c i ≠ 0).sup binWt) := by sorry

end GongMSD
