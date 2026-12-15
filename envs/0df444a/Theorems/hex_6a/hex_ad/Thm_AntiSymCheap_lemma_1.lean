-- Prove2me | Theorems.hex_6a.hex_ad.Thm_AntiSymCheap_lemma_1
-- name    : AntiSymCheap.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:06.050338+00:00
-- url     : https://prove2.me/theorems/6aad8ecc-8e62-5b62-9f07-699aab3c67d7
-- title:
--   Lemma 1: $(1-\sum_{i\le k}P_{(i,k+1)})\Pi^k_{\rm anti}=\Pi^k_{\rm anti}(1-\sum_{i\le k}P_{(i,k+1)})=(k+1)\Pi^{k+1}_{\rm anti}$
-- statement:
--   For all $d$ and $k+1\le n$, as operators on $(\mathbb C^d)^{\otimes n}$:
--   $$\Big(1-\sum_{i=1}^kP_{(i,k+1)}\Big)\Pi^k_{\rm anti}=\Pi^k_{\rm anti}\Big(1-\sum_{i=1}^kP_{(i,k+1)}\Big)=(k+1)\,\Pi^{k+1}_{\rm anti}.$$
--
--   Differences from the source:
--   - encoding: qudits numbered 1, …, n → qudits numbered 0, …, n−1 (Fin n); reason: Lean convention; every instance is the same
--   - reading: k (range not stated) → every k with k + 1 ≤ n; reason: P_{(i,k+1)} must act on (ℂ^d)^{⊗n}; k = 0 is included and both sides are then the identity
-- source:
--   arXiv:2610.06737v1, Lemma 1, p. 7

import Mathlib
import Definitions.hex_54.hex_92.Def_AntiSymCheap_Basic

/-!
# Lemma 1

arXiv:2610.06737v1, Lemma 1, p. 7.
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Lemma 1 (p. 7): on `(ℂ^d)^{⊗n}` with `k + 1 ≤ n`,
`(1 − Σ_{i=1}^k P_{(i,k+1)}) Π^k_anti = Π^k_anti (1 − Σ_{i=1}^k P_{(i,k+1)}) = (k+1) Π^{k+1}_anti`
(qudits `0`-based: the paper's qudit `k+1` is Lean's `k`). -/
theorem lemma_1 (d n k : ℕ) (hk : k + 1 ≤ n) :
    (1 - ∑ i ∈ firstK n k, transOp d n i ⟨k, by omega⟩) * antiProj d n k =
        ((k + 1 : ℕ) : ℂ) • antiProj d n (k + 1) ∧
      antiProj d n k * (1 - ∑ i ∈ firstK n k, transOp d n i ⟨k, by omega⟩) =
        ((k + 1 : ℕ) : ℂ) • antiProj d n (k + 1) := by sorry

end AntiSymCheap
