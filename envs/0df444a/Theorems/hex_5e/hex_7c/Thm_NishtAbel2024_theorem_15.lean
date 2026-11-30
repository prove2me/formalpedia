-- Prove2me | Theorems.hex_5e.hex_7c.Thm_NishtAbel2024_theorem_15
-- name    : NishtAbel2024.theorem_15
-- status  : Disproved
-- author  : @kmehltretter82
-- created : 2026-10-31T19:07:47.330286+00:00
-- url     : https://prove2.me/theorems/5e7c8563-e0a1-46a1-9a0a-b2c0a8e1efc2
-- title:
--   Main Soundness Theorem: Type Safety and Strong Normalization of Algorithm 2 (Theorem 15)
-- statement:
--   Theorem 15 (Section 6.5, p. 59): For any semantically valid global signature `sig` (`SemSigValid sig`) and any unannotated System `F_ω^c` mutual block `Ξ` accepted by Algorithm 2 (`Algorithm2Accepts sig Ξ Ξannot`), the resulting size-annotated mutual block `Ξannot` is well-typed in System `F_ω^{cop, SCT}` (`MutualBlockTyping sig Ξannot`) and semantically valid / strongly normalizing (`SemMutualBlockValid sig Ξannot`).
--
--   **Superseded.** This is the first formalization of Theorem 15 (p. 59) of the
--   thesis. It is refuted by the accepted disproof
--   `9195b5f7-de63-4b2b-bba7-b74cad323453`: an existing global function returns a
--   function that is only added later, in the new block, and the new function returns
--   the existing one. Algorithm 2 accepts the new block, since it contains no
--   recursive call within the block, yet the two functions reduce to each other
--   forever. The formal statement lets the existing signature refer to functions
--   defined after it, which the thesis's scope discipline excludes, so the
--   counterexample does not refute Theorem 15 as stated in the thesis. Corrected
--   statement: `NishtAbel2024V2.theorem_15`. It assumes a well-scoped block extension
--   (`scopeBlockExtension`) and Algorithm 2 extended with a final type check of each
--   size-annotated clause (`PostcheckedAlgorithm2Accepts`).
-- source:
--   Kanstantsin Nisht, 'Type-Based Termination Checking in Agda', Master's Thesis in Computer Science and Engineering, Chalmers University of Technology and University of Gothenburg (supervised by Andreas Abel), 2024; extended abstract by Kanstantsin Nisht and Andreas Abel, 30th International Conference on Types for Proofs and Programs (TYPES 2024). Section 6.5, Theorem 15 (p. 59).

import Definitions.hex_c3.hex_95.Def_NishtAbel2024_Syntax
import Definitions.hex_72.hex_cd.Def_NishtAbel2024_Semantics
import Definitions.hex_10.hex_8f.Def_NishtAbel2024_Inference

namespace NishtAbel2024

/-- Theorem 15 (Soundness of termination checking, Section 6.5, p. 59):
If `⊨ Σ` (`SemSigValid sig`) and Algorithm 2 accepts a mutually recursive block `Ξ`
(`Algorithm2Accepts sig Ξ Ξannot`), then the size-annotated block `Ξannot` is well-typed in
System `F_ω^{cop, SCT}` (`MutualBlockTyping sig Ξannot`) and is semantically sound / strongly
normalizing (`SemMutualBlockValid sig Ξannot`). -/
theorem theorem_15
    (sig : GlobalSig) (Ξ Ξannot : MutualBlock)
    (hsig : SemSigValid sig)
    (hacc : Algorithm2Accepts sig Ξ Ξannot) :
    MutualBlockTyping sig Ξannot ∧ SemMutualBlockValid sig Ξannot := by
  sorry

end NishtAbel2024
