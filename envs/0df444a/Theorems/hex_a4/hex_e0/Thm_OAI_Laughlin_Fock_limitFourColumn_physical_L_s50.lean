-- Prove2me | Theorems.hex_a4.hex_e0.Thm_OAI_Laughlin_Fock_limitFourColumn_physical_L_s50
-- name    : OAI.Laughlin.Fock.limitFourColumn_physical_L_s50
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-31T20:43:25.355857+00:00
-- url     : https://prove2.me/theorems/a4e0c26f-222b-4c4b-bf15-8fdc12af4511
-- title:
--   OAI.Laughlin.Fock.limitFourColumn_physical_L_s50: intermediate lemma from OpenAI, A Fock-space inequality and the Laughlin spectral gap
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Laughlin.planar_gap`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A Fock-space inequality and the Laughlin spectral gap*, OpenAI Math Release, September 24, 2026, result family 269, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Laughlin.Fock.limitFourColumn_physical_L` of [lean/OAI/Analysis/Laughlin/FourBody/PhysicalColumn.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Laughlin/FourBody/PhysicalColumn.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Laughlin.Fock`, with `open scoped BigOperators`, `open Spin`):
--
--   ```lean
--   theorem limitFourColumn_physical_L_s50 (Q r D : ℕ) (hr : r ≤ D) (hor : Odd r)
--       (a b c d : Fin (Q+1)) (hab : a < b) (hbc : b < c) (hcd : c < d)
--       (hT : a.val+b.val+c.val+d.val=D+1) :
--       occupationInner Q (limitFourColumn Q r D)
--         (create a (create b (create c (create d (1 : Space Q))))) =
--         ((Real.sqrt (sourceCopyWeight D r /
--           ((a.val.factorial : ℝ)*b.val.factorial*c.val.factorial*d.val.factorial)) *
--           (Certificate.L D r (a.val,b.val,c.val,d.val) : ℝ) : ℝ) : ℂ)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Laughlin.Certificate.L` (definitions bundle `OAIQ050L000` of this split); `OAI.Laughlin.Fock.create` and `OAI.Laughlin.Fock.occupationInner` (definitions bundle `OAIQ050L006` of this split); `OAI.Laughlin.Spin.sourceCopyWeight` (definitions bundle `OAIQ050L007` of this split); `OAI.Laughlin.Fock.limitFourColumn` (definitions bundle `OAIQ050L012` of this split); `OAI.Laughlin.Fock.Orbital` and `OAI.Laughlin.Fock.Space` (the published bundle `Def_LaughlinPlanar`).
--
--   **Used by.** The proof of `OAI.Laughlin.Fock.limitFourColumn_occupation_coefficient_s50` of this split imports it.
-- source:
--   OpenAI, A Fock-space inequality and the Laughlin spectral gap, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 269; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Laughlin/FourBody/PhysicalColumn.lean (declaration OAI.Laughlin.Fock.limitFourColumn_physical_L)

import Mathlib
import Definitions.hex_cb.hex_ef.Def_LaughlinPlanar
import Definitions.hex_8a.hex_bc.Def_OAIQ050L012

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Fock
open scoped BigOperators
open Spin

theorem limitFourColumn_physical_L_s50 (Q r D : ℕ) (hr : r ≤ D) (hor : Odd r)
    (a b c d : Fin (Q+1)) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hT : a.val+b.val+c.val+d.val=D+1) :
    occupationInner Q (limitFourColumn Q r D)
      (create a (create b (create c (create d (1 : Space Q))))) =
      ((Real.sqrt (sourceCopyWeight D r /
        ((a.val.factorial : ℝ)*b.val.factorial*c.val.factorial*d.val.factorial)) *
        (Certificate.L D r (a.val,b.val,c.val,d.val) : ℝ) : ℝ) : ℂ) := by
  sorry

end Laughlin.Fock

end OAI
end
