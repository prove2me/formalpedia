-- Prove2me | Theorems.hex_a8.hex_f6.Thm_UpperTheory_V_Win_layerdisc
-- name    : UpperTheory.V.Win.layerdisc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:48:39.947985+00:00
-- url     : https://prove2.me/theorems/a8f6afd7-af94-5cd8-965d-2ee8c7afe7a7
-- title:
--   Win: layerdisc
-- statement:
--   The Win construction uses the layerdisc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Layerdisc.lean#L8-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Layerdisc.lean#L8-L70

import Mathlib
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_02.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Layeremb
import Definitions.hex_53.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Imports
import Definitions.hex_7d.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Layerdisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.GaloisCohomology UpperTheory.Top UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Win

theorem UpperTheory.V.Win.layerdisc :
    ∀ (l j n1 N0 : ℕ), l.Prime → 0 < N0 → ∃ (n0 : ℕ) (c0 : ℝ), 0 ≤ c0 ∧
      ∀ (P : ℕ) (w : ℝ), 0 < P → 1 ≤ w → Real.log (P : ℝ) ≤ w →
        ∀ (L₀ L₁ : Type) [Field L₀] [NumberField L₀] [Field L₁] [NumberField L₁] [Algebra L₀ L₁],
          Module.finrank ℚ L₀ ≤ n1 → Nonempty (L₀ →ₐ[ℚ] CyclotomicField (N0 * P) ℚ) → IsLayer l j L₀ L₁ →
            Module.finrank ℚ L₁ ≤ n0 ∧ Real.log (2 * ((discr L₁).natAbs : ℝ)) ≤ c0 * w := by sorry
