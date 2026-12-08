-- Prove2me | Theorems.hex_72.hex_1e.Thm_LocalDecodersFT_proposition_5_1
-- name    : LocalDecodersFT.proposition_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:28.326814+00:00
-- url     : https://prove2.me/theorems/721ec685-70a2-535c-99bd-f8824ba5a494
-- title:
--   Proposition 5.1 — defect monotonicity (toric code)
-- statement:
--   For the toric-code CA decoder on $\mathbb Z^2$ (Algorithm 2) with clock period $q=3$, started from the default configuration with finitely many initial errors, the number of defects is non-increasing in time.
--
--   Differences from the source:
--   - encoding: the number of defects → the cardinality in ℕ ∪ {∞} of the set of defect sites; reason: for finitely many initial errors the set is finite; this avoids a junk value for infinite sets
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Proposition 5.1, p. 40

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

namespace LocalDecodersFT

/-- Proposition 5.1 (defect monotonicity; arXiv:2609.11457v2, p. 40). For the toric-code CA
decoder on `ℤ²` with clock period `q = 3`, started from the default configuration with finitely
many initial errors, the number of defects is non-increasing in time. -/
theorem proposition_5_1 (Ex Ey : Finset Z2) (t : ℕ) :
    {r : Z2 | (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) (t + 1)).s r = 1}.encard ≤
      {r : Z2 | (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).s r = 1}.encard := by sorry

end LocalDecodersFT
