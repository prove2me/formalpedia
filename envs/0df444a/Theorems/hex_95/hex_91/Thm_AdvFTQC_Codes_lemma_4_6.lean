-- Prove2me | Theorems.hex_95.hex_91.Thm_AdvFTQC_Codes_lemma_4_6
-- name    : AdvFTQC.Codes.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T07:26:31.494399+00:00
-- url     : https://prove2.me/theorems/95912349-d823-533a-83f6-4704a924bc0a
-- title:
--   Lemma 4.6 — nested fields with $E_i\subseteq\mathbb F_{q_0}$ and $A_i$ of degree $\ge\ell_i-k_i+1$ over $\mathbb F_{q_{i-1}}$ give $d_X\ge\prod_i(\ell_i-k_i+1)$
-- statement:
--   Let $F=\mathbb F_q$ be a finite field, $u$ a positive integer, and $(\ell_i,A_i,E_i,\beta_i)_{i\in[u]}$ data as in Definition 4.1, with $k_i=|A_i|$. Let $C$ be the code $C(q,u,(\ell_i,A_i,E_i,\beta_i)_{i\in[u]})$. Assume there is a sequence of nested subfields $\mathbb F_{q_0}\subseteq\mathbb F_{q_1}\subseteq\dots\subseteq\mathbb F_{q_u}=\mathbb F_q$ such that, for every $i\in[u]$:
--
--   - $E_i\subseteq\mathbb F_{q_0}$;
--   - every $a\in A_i$ lies in $\mathbb F_{q_i}$ and its minimal polynomial over $\mathbb F_{q_{i-1}}$ has degree $\ge\ell_i-k_i+1$.
--
--   Then $C$ has X-distance $d_X\ge\prod_{i\in[u]}(\ell_i-k_i+1)$.
--
--   Differences from the source:
--   - encoding: $[u]$ with $u$ a positive integer → `Fin u` with `0 < u`; factor `i : Fin u` is the paper's $i+1$, so its fields are `K i.succ` over `K i.castSucc`; reason: relabelling; same instances.
--   - encoding: the chain $\mathbb F_{q_0}\subseteq\dots\subseteq\mathbb F_{q_u}=\mathbb F_q$ → `K : Fin (u+1) → Subfield F`, monotone, with `K (Fin.last u) = ⊤`; reason: every subfield of the finite field $\mathbb F_q$ is a finite field $\mathbb F_{q_j}$; same instances.
--   - encoding: "degree (of the minimal polynomial) over $\mathbb F_{q_{i-1}}$" → `(minpoly (K i.castSucc) a).natDegree`; reason: $a$ is algebraic over every subfield because $F$ is finite, so `minpoly` is the minimal polynomial and not the junk value $0$; same instances.
--   - encoding: $d_X$ → `xDistance` in `ℕ∞`; reason: the paper's minimum with $\min\emptyset=\infty$; same instances.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 4.6, p. 36

import Mathlib
import Definitions.hex_98.hex_2a.Def_AdvFTQC_Codes_CSSSubsystemCode
import Definitions.hex_2b.hex_5d.Def_AdvFTQC_Codes_PolyEvalProductCode

namespace AdvFTQC.Codes

/-- **Lemma 4.6** (arXiv:2608.16857v2, p. 36). Define all variables as in Definition 4.1, with
`kᵢ = |Aᵢ|`. Assume that there is a sequence of nested fields
`F_{q₀} ⊆ F_{q₁} ⊆ ⋯ ⊆ F_{q_u} = F_q` (subfields `K 0 ≤ K 1 ≤ ⋯ ≤ K u = ⊤` of `F`) such that for
`i ∈ [u]`, `Eᵢ ⊆ F_{q₀}`, and `Aᵢ` is a subset of those elements of `F_{qᵢ}` whose minimal
polynomial over `F_{q_{i−1}}` has degree `≥ ℓᵢ − kᵢ + 1`. Then `C` has X-distance
`d_X ≥ ∏_{i ∈ [u]} (ℓᵢ − kᵢ + 1)`. Indices are `0`-based: factor `i : Fin u` is the paper's
`i + 1`, with fields `K i.succ` (`F_{q_{i+1}}`) over `K i.castSucc` (`F_{q_i}`). -/
theorem lemma_4_6 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u : ℕ) (hu : 0 < u)
    (D : PolyEvalData F (Fin u)) (hD : D.WellDefined)
    (K : Fin (u + 1) → Subfield F) (hK : Monotone K) (hKtop : K (Fin.last u) = ⊤)
    (hE : ∀ i, ∀ x ∈ D.E i, x ∈ K 0)
    (hA : ∀ i : Fin u, ∀ a ∈ D.A i, a ∈ K i.succ ∧
      D.ℓ i - (D.A i).card + 1 ≤ (minpoly (K i.castSucc) a).natDegree) :
    ((∏ i, (D.ℓ i - (D.A i).card + 1) : ℕ) : ℕ∞) ≤ D.code.xDistance := by sorry

end AdvFTQC.Codes
