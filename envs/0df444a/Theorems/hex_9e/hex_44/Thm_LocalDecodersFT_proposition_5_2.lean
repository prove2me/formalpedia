-- Prove2me | Theorems.hex_9e.hex_44.Thm_LocalDecodersFT_proposition_5_2
-- name    : LocalDecodersFT.proposition_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:27.800607+00:00
-- url     : https://prove2.me/theorems/9e442ae5-17a6-5f28-ac01-b81e41384bbd
-- title:
--   Proposition 5.2 — directed movement (toric code)
-- statement:
--   Let $X$ be a defect worldline (association rules of p. 40) of a run of the toric-code decoder ($q=3$) from the default configuration, alive at the times $0,\dots,T$. Then for every $t\in\{0,\dots,T-1\}$
--   $$X(t+1)\in\{X(t),\,X(t)-\hat x,\,X(t)-\hat y\}.$$
--
--   Differences from the source:
--   - generalization: a defect worldline alive exactly at t = 0, …, T in a run whose initial errors lie in a cluster of diameter W → every worldline alive at least at t = 0, …, T, in a run from the default configuration with any initial errors; reason: the paper's worldlines satisfy the hypothesis; nothing in the statement uses W or the termination at T
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Proposition 5.2, p. 40

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

namespace LocalDecodersFT

/-- Proposition 5.2 (directed movement property; arXiv:2609.11457v2, p. 40). For every defect
worldline `X` of a run of the toric-code decoder (`q = 3`) from the default configuration, alive
at the times `0, …, T`, and every `t ∈ {0, …, T−1}`, `X(t+1) ∈ {X(t), X(t) − x̂, X(t) − ŷ}`. -/
theorem proposition_5_2 (Ex Ey : Z2 → ZMod 2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline 3 (toricRun 3 Ex Ey) X T) (t : ℕ) (ht : t < T) :
    X (t + 1) = X t ∨ X (t + 1) = X t - xhat ∨ X (t + 1) = X t - yhat := by sorry

end LocalDecodersFT
