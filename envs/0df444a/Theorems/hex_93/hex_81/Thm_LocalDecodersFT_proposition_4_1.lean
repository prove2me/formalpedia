-- Prove2me | Theorems.hex_93.hex_81.Thm_LocalDecodersFT_proposition_4_1
-- name    : LocalDecodersFT.proposition_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:45.045566+00:00
-- url     : https://prove2.me/theorems/9381afa5-6d9b-5034-89a4-2b1617195668
-- title:
--   Proposition 4.1 — defect monotonicity (repetition code)
-- statement:
--   For the repetition-code CA decoder on $\mathbb Z$ (Algorithm 1) with clock period $q\ge2$, started from the default configuration with a finite initial error set, the number of defects is non-increasing in time:
--   $$\#\{x:s(x,t+1)=1\}\le\#\{x:s(x,t)=1\}\qquad(t\ge0).$$
--
--   Because of this, no new defect worldlines are ever created.
--
--   Differences from the source:
--   - encoding: the number of defects → the cardinality in ℕ ∪ {∞} of the set of defect sites; reason: for finitely many initial errors the set is finite; this avoids a junk value for infinite sets
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Proposition 4.1, p. 29

import Mathlib
import Definitions.hex_1e.hex_b7.Def_LocalDecodersFT_RepetitionCA

namespace LocalDecodersFT

/-- Proposition 4.1 (defect monotonicity; arXiv:2609.11457v2, p. 29). For the repetition-code CA
decoder on `ℤ` with clock period `q ≥ 2`, started from the default configuration with a finite
initial error set, the number of defects is non-increasing in time. -/
theorem proposition_4_1 (q : ℕ) (hq : 2 ≤ q) (E : Finset ℤ) (t : ℕ) :
    {x : ℤ | (repRun q (finIndicator E) (t + 1)).s x = 1}.encard ≤
      {x : ℤ | (repRun q (finIndicator E) t).s x = 1}.encard := by sorry

end LocalDecodersFT
