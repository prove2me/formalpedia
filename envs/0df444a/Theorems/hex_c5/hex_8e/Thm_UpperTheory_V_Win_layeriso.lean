-- Prove2me | Theorems.hex_c5.hex_8e.Thm_UpperTheory_V_Win_layeriso
-- name    : UpperTheory.V.Win.layeriso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:34:07.432201+00:00
-- url     : https://prove2.me/theorems/c58e8283-9e32-592d-845d-1a8ef35cfc7a
-- title:
--   Win: layeriso
-- statement:
--   The Win construction uses the layeriso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Layeriso.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Layeriso.lean#L38-L46

import Mathlib
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_a8.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Layeriso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.GaloisCohomology UpperTheory.Top UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Win

theorem UpperTheory.V.Win.layeriso :
    ∀ (l j : ℕ), l.Prime → ∀ (L₀ L₀' L₁ L₁' : Type) [Field L₀] [NumberField L₀] [Field L₀'] [NumberField L₀']
      [Field L₁] [NumberField L₁] [Field L₁'] [NumberField L₁'] [Algebra L₀ L₁] [Algebra L₀' L₁'],
        Nonempty (L₀ ≃+* L₀') → IsLayer l j L₀ L₁ → IsLayer l j L₀' L₁' → Nonempty (L₁ ≃+* L₁') := by sorry
