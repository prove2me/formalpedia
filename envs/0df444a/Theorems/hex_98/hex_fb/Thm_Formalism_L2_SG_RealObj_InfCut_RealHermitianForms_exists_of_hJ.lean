-- Prove2me | Theorems.hex_98.hex_fb.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_exists_of_hJ
-- name    : Formalism.L2.SG.RealObj.InfCut.RealHermitianForms.exists_of_hJ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:44:27.698665+00:00
-- url     : https://prove2.me/theorems/98fb50ed-13a1-5f8b-a6b1-1a37dbc716f3
-- title:
--   Real Hermitian Forms: exists of h J
-- statement:
--   The Real Hermitian Forms construction uses the exists of h J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RealHermitianForms.lean#L72-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RealHermitianForms.lean#L72-L90

import Mathlib
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_e8.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealHermitianForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
variable {n : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.RealHermitianForms.exists_of_hJ (E : Matrix (Fin n) (Fin n) ℂ) (hE : ∀ x y, hJ ε (E *ᵥ x) (E *ᵥ y) = hJ ε x y) :
    ∃ s : Formalism.REAL.UJ ε, uMat s = E := by sorry
