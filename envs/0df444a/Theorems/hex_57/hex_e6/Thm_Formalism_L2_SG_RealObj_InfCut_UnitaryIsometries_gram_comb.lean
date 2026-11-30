-- Prove2me | Theorems.hex_57.hex_e6.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_gram_comb
-- name    : Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.gram_comb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:35:12.444616+00:00
-- url     : https://prove2.me/theorems/57e62323-483e-5ae7-b82b-c3e63995230b
-- title:
--   Unitary Isometries: gram comb
-- statement:
--   The Unitary Isometries construction uses the gram comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L250-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L250-L258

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

theorem Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.gram_comb {m : ℕ} (x : Fin m → Fin n → ℂ) (A : Matrix (Fin m) (Fin m) ℂ) (k l : Fin m) :
    hJ ε (∑ i, A i k • x i) (∑ j, A j l • x j) = (star A * gram ε x * A) k l := by sorry
