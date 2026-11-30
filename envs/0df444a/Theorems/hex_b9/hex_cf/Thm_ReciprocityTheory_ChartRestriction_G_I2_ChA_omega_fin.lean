-- Prove2me | Theorems.hex_b9.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_I2_ChA_omega_fin
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ChA.omega_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:02:13.294976+00:00
-- url     : https://prove2.me/theorems/b9cf600d-3bf4-41ec-8725-a57ab3b071de
-- title:
--   Ch A: omega fin
-- statement:
--   The Ch A construction uses the omega fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/CharMain.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/CharMain.lean#L10-L25

import Definitions.hex_8c.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_InvBuild
import Definitions.hex_e7.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitO
import Definitions.hex_8d.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CharMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.ChA

theorem ReciprocityTheory.ChartRestriction.G.I2.ChA.omega_fin {E : Type} [Field E] [NumberField E] [IsCMField E] :
    ∃ ω : Fin (Module.finrank ℚ E) → 𝓞 E, LinearIndependent ℚ (fun j => (ω j : E)) ∧
      ∀ j (τ : E →+* ℂ), ‖τ (ω j : E)‖ ≤ omStar (E := E) := by sorry
