-- Prove2me | Theorems.hex_b5.hex_5a.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_step_exists
-- name    : Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.step_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:35:14.027208+00:00
-- url     : https://prove2.me/theorems/b55aa1fa-147f-51cb-8764-11317a56e1a0
-- title:
--   Unitary Isometries: step exists
-- statement:
--   The Unitary Isometries construction uses the step exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L151-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L151-L200

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.step_exists (x y : Fin n → ℂ) (hxy : hJ ε x x = hJ ε y y) (hx : hJ ε x x ≠ 0) :
    ∃ g, IsIsom ε g ∧ g *ᵥ x = y ∧ ∀ p, hJ ε x p = 0 → hJ ε y p = 0 → g *ᵥ p = p := by sorry
