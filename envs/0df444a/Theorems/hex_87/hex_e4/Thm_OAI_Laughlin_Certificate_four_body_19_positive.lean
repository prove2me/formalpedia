-- Prove2me | Theorems.hex_87.hex_e4.Thm_OAI_Laughlin_Certificate_four_body_19_positive
-- name    : OAI.Laughlin.Certificate.four_body_19_positive
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-28T06:49:53.661623+00:00
-- url     : https://prove2.me/theorems/87e413da-1524-4490-abe6-6781de719e0c
-- title:
--   OAI.Laughlin.Certificate.four_body_19_positive: intermediate lemma from OpenAI, Uniform stability of the spherical Laughlin gap (result family 269)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Laughlin.mainTarget_proved`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Uniform stability of the spherical Laughlin gap (result family 269)*, OpenAI Math Release, October 5, 2026, result family 269, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Laughlin.Certificate.four_body_19_positive` of [lean/OAI/Analysis/Laughlin/FiniteFlux/Positive19.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Laughlin/FiniteFlux/Positive19.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Laughlin.Certificate`):
--
--   ```lean
--   theorem four_body_19_positive :
--       ((compressedRational 19).map (Rat.castHom ℝ)).PosSemidef
--   ```
--
--   **Definitions.** The statement is written with `OAI.Laughlin.Certificate.compressedRational` (definitions bundle `OAIQ047L000` of this split).
--
--   **Used by.** The proofs of `OAI_Laughlin_Certificate_four_body_certificates` and `OAI.Laughlin.Certificate.scaled_four_body_certificates` of this split import it.
-- source:
--   OpenAI, Uniform stability of the spherical Laughlin gap (result family 269), OpenAI Math Release, October 5, 2026, https://github.com/openai/math (result family 269; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Uniform-Stability-of-the-Spherical-Laughlin-Gap-October-5-2026/uniform-stability-spherical-laughlin-gap.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Laughlin/FiniteFlux/Positive19.lean (declaration OAI.Laughlin.Certificate.four_body_19_positive)

import Mathlib
import Definitions.hex_fc.hex_4f.Def_OAIQ047L000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem four_body_19_positive :
    ((compressedRational 19).map (Rat.castHom ℝ)).PosSemidef := by
  sorry

end Laughlin.Certificate

end OAI
end
