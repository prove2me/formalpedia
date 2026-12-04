-- Prove2me | Theorems.hex_c1.hex_e4.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_famSc
-- name    : Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.hJ_famSc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:41:33.878687+00:00
-- url     : https://prove2.me/theorems/c1e437cd-e9a0-58a0-8268-4822ae2137ce
-- title:
--   Unitary Isometries: h J fam Sc
-- statement:
--   The Unitary Isometries construction uses the h J fam Sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianZZEqNeg.lean#L63-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianZZEqNeg.lean#L63-L79

import Mathlib
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n r : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.hJ_famSc (sc : ℝ) (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (T : ℂ)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hez : ∀ a, hJ ε (e a) z = 0) (hzz : hJ ε z z = -T)
    (a b : Fin (r + 1)) :
    hJ ε (famSc sc e z a) (famSc sc e z b) = if a = Fin.last r ∧ b = Fin.last r then -T else 0 := by sorry
