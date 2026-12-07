-- Prove2me | Theorems.hex_db.hex_04.Thm_CitySigma_or_shvzk
-- name    : CitySigma.or_shvzk
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:06.155096+00:00
-- url     : https://prove2.me/theorems/db04fc46-0353-5a4b-a4a9-113194762e4a
-- title:
--   OR composition (CDS94) is perfectly special honest-verifier zero knowledge
-- statement:
--   If $S_1$ and $S_2$ are perfectly special-HVZK, so is `orSigma S₁ S₂`: on every statement pair, for every witness for either branch and every challenge $c$, the honest OR-transcript $(a,z)$ has exactly the distribution of the OR-simulator. In particular the transcript distribution against the honest verifier does not depend on which branch the witness is for.
-- source:
--   Cramer, Damgård, Schoenmakers, Proofs of Partial Knowledge and Simplified Design of Witness Hiding Protocols, CRYPTO 1994, https://doi.org/10.1007/3-540-48658-5_19

import Definitions.hex_13.hex_71.Def_CitySigma

namespace CitySigma

/-- **OR composition is perfectly special-HVZK (CDS94).** If both protocols are perfectly
special-HVZK, then for every statement pair, every witness for either branch, and every
challenge, the honest OR-transcript has exactly the distribution of the OR-simulator. In
particular it does not depend on which branch the witness is for (witness
indistinguishability against the honest verifier). -/
theorem or_shvzk {Ch : Type} [Fintype Ch] [AddCommGroup Ch] (S₁ S₂ : SigmaProtocol Ch)
    (h₁ : S₁.SHVZK) (h₂ : S₂.SHVZK) :
    (orSigma S₁ S₂).SHVZK := by sorry

end CitySigma
