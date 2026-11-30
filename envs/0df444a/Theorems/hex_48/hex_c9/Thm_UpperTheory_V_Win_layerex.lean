-- Prove2me | Theorems.hex_48.hex_c9.Thm_UpperTheory_V_Win_layerex
-- name    : UpperTheory.V.Win.layerex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:34:07.077134+00:00
-- url     : https://prove2.me/theorems/48c91531-5425-5a89-a244-070ba12ee21a
-- title:
--   Win: layerex
-- statement:
--   The Win construction uses the layerex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Layerex.lean#L66-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Layerex.lean#L66-L101

import Mathlib
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_2f.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Layerex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.GaloisCohomology UpperTheory.Top UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Win
open Polynomial

theorem UpperTheory.V.Win.layerex :
    ∀ (l j : ℕ), l.Prime → ∀ (L : Type) [Field L] [NumberField L], HasMuQ l L →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L'), IsLayer l j L L' := by sorry
