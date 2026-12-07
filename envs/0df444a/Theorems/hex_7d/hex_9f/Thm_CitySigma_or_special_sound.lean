-- Prove2me | Theorems.hex_7d.hex_9f.Thm_CitySigma_or_special_sound
-- name    : CitySigma.or_special_sound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:05.601006+00:00
-- url     : https://prove2.me/theorems/7d9fd7cb-0ac7-5a93-9b96-20957c399735
-- title:
--   OR composition (CDS94) is special sound
-- statement:
--   If $S_1$ and $S_2$ are special sound, so is `orSigma S₁ S₂`: from two accepting OR-transcripts with the same first message and different challenges, the OR-extractor computes a witness for $x_1$ or for $x_2$.
-- source:
--   Cramer, Damgård, Schoenmakers, Proofs of Partial Knowledge and Simplified Design of Witness Hiding Protocols, CRYPTO 1994, https://doi.org/10.1007/3-540-48658-5_19

import Definitions.hex_13.hex_71.Def_CitySigma

namespace CitySigma

/-- **OR composition is special sound (CDS94).** From two accepting OR-transcripts with the
same first message and different challenges, the OR-extractor computes a witness for one of
the two statements. -/
theorem or_special_sound {Ch : Type} [Fintype Ch] [AddCommGroup Ch] (S₁ S₂ : SigmaProtocol Ch)
    (h₁ : S₁.SpecialSound) (h₂ : S₂.SpecialSound) :
    (orSigma S₁ S₂).SpecialSound := by sorry

end CitySigma
