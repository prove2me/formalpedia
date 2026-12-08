-- Prove2me | Theorems.hex_b6.hex_fe.Thm_LocalDecodersFT_lemma_5_4
-- name    : LocalDecodersFT.lemma_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:42.602064+00:00
-- url     : https://prove2.me/theorems/b6fe0539-be2c-53f9-96bd-46737b8bb8e4
-- title:
--   Lemma 5.4 — message persistence (toric code)
-- statement:
--   Let $X$ be a defect worldline of a run of the toric-code decoder ($q=3$) from the default configuration, alive at the times $0,\dots,T$. For every $t\in\{1,\dots,T\}$, every $t'\in[t,T]$ and every $(i,j)\in\mathcal M_2$,
--   $$m_{ij}(X(t),t')=1.$$
--
--   Differences from the source:
--   - generalization: a defect worldline alive exactly at t = 0, …, T in a run whose initial errors lie in a cluster of diameter W → every worldline alive at least at t = 0, …, T, in a run from the default configuration with any initial errors; reason: the paper's worldlines satisfy the hypothesis; nothing in the statement uses W or the termination at T
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Lemma 5.4, p. 40

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

namespace LocalDecodersFT

/-- Lemma 5.4 (message persistence; arXiv:2609.11457v2, p. 40). For every defect worldline `X`
of a run of the toric-code decoder (`q = 3`) from the default configuration, alive at the times
`0, …, T`, every `t ∈ {1, …, T}`, every `t' ∈ [t, T]` and every `(i, j) ∈ ℳ₂`,
`m_{ij}(X(t), t') = 1`. -/
theorem lemma_5_4 (Ex Ey : Z2 → ZMod 2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline 3 (toricRun 3 Ex Ey) X T) (t t' : ℕ) (ht1 : 1 ≤ t)
    (htt' : t ≤ t') (ht'T : t' ≤ T) (ch : Chan) :
    (toricRun 3 Ex Ey t').m ch (X t) = true := by sorry

end LocalDecodersFT
