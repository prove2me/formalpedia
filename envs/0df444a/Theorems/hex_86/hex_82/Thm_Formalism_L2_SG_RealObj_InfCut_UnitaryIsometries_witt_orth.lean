-- Prove2me | Theorems.hex_86.hex_82.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_witt_orth
-- name    : Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.witt_orth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:02:32.192047+00:00
-- url     : https://prove2.me/theorems/868246df-eaec-5c05-8000-7eef97ecba7a
-- title:
--   Unitary Isometries: witt orth
-- statement:
--   The Unitary Isometries construction uses the witt orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L208-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L208-L233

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

theorem Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.witt_orth {m : ℕ} (d d' : Fin m → Fin n → ℂ) (hG : ∀ i j, hJ ε (d i) (d j) = hJ ε (d' i) (d' j))
    (horth : ∀ i j, i ≠ j → hJ ε (d i) (d j) = 0) (hnz : ∀ i, hJ ε (d i) (d i) ≠ 0) :
    ∃ g, IsIsom ε g ∧ ∀ i, g *ᵥ d i = d' i := by sorry
