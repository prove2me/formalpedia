-- Prove2me | Theorems.hex_b6.hex_09.Thm_LocalDecodersFT_lemma_5_3
-- name    : LocalDecodersFT.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:56.512775+00:00
-- url     : https://prove2.me/theorems/b609c0c9-bc5a-54f0-8f2f-8c1e50b76102
-- title:
--   Lemma 5.3 — trivial message persistence (toric code)
-- statement:
--   Let $X$ be a defect worldline of a run of the toric-code decoder ($q=3$) from the default configuration, alive at the times $0,\dots,T$. For every $t\in\{1,\dots,T\}$ and every $(i,j)\in\mathcal M_2=\{(0,0),(1,0),(0,1)\}$,
--   $$m_{ij}(X(t),t)=m_{ij}(X(t),t+1)=1.$$
--
--   Differences from the source:
--   - generalization: a defect worldline alive exactly at t = 0, …, T in a run whose initial errors lie in a cluster of diameter W → every worldline alive at least at t = 0, …, T, in a run from the default configuration with any initial errors; reason: the paper's worldlines satisfy the hypothesis; nothing in the statement uses W or the termination at T
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Lemma 5.3, p. 40

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

namespace LocalDecodersFT

/-- Lemma 5.3 (trivial message persistence; arXiv:2609.11457v2, p. 40). For every defect
worldline `X` of a run of the toric-code decoder (`q = 3`) from the default configuration, alive
at the times `0, …, T`, every `t ∈ {1, …, T}` and every `(i, j) ∈ ℳ₂`,
`m_{ij}(X(t), t) = m_{ij}(X(t), t+1) = 1`. -/
theorem lemma_5_3 (Ex Ey : Z2 → ZMod 2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline 3 (toricRun 3 Ex Ey) X T) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (ch : Chan) :
    (toricRun 3 Ex Ey t).m ch (X t) = true ∧ (toricRun 3 Ex Ey (t + 1)).m ch (X t) = true := by sorry

end LocalDecodersFT
