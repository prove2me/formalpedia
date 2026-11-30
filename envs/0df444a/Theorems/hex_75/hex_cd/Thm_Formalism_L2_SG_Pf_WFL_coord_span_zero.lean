-- Prove2me | Theorems.hex_75.hex_cd.Thm_Formalism_L2_SG_Pf_WFL_coord_span_zero
-- name    : Formalism.L2.SG.Pf.WFL.coord_span_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:57:20.741883+00:00
-- url     : https://prove2.me/theorems/75cd46d9-7c64-5762-bcd1-0aec2896d3a6
-- title:
--   WFL: coord span zero
-- statement:
--   The WFL construction uses the coord span zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/BesselFrame.lean#L277-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/BesselFrame.lean#L277-L284

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants
open scoped InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}

theorem Formalism.L2.SG.Pf.WFL.coord_span_zero (i : Fin (2 * r + k + 1)) (S : Set (Fin (2 * r + k + 1) → ℂ))
    (hS : ∀ x ∈ S, (Qi ε e f wf z0 *ᵥ x) i = 0) {y : Fin (2 * r + k + 1) → ℂ} (hy : y ∈ Submodule.span ℂ S) :
    (Qi ε e f wf z0 *ᵥ y) i = 0 := by sorry
