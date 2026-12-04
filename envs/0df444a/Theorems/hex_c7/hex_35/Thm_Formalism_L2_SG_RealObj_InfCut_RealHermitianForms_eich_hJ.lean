-- Prove2me | Theorems.hex_c7.hex_35.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_eich_hJ
-- name    : Formalism.L2.SG.RealObj.InfCut.RealHermitianForms.eich_hJ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:44:44.920704+00:00
-- url     : https://prove2.me/theorems/c7353aff-3331-58e8-8d8b-cfc2d0032578
-- title:
--   Real Hermitian Forms: eich h J
-- statement:
--   The Real Hermitian Forms construction uses the eich h J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RealHermitianForms.lean#L110-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RealHermitianForms.lean#L110-L118

import Mathlib
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_e8.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealHermitianForms
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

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

theorem Formalism.L2.SG.RealObj.InfCut.RealHermitianForms.eich_hJ (u w : Fin n → ℂ) (κ : ℂ) (huu : hJ ε u u = 0) (huw : hJ ε u w = 0)
    (hκ : κ + conj κ = -hJ ε w w) (x y : Fin n → ℂ) :
    hJ ε (eichL ε u w κ x) (eichL ε u w κ y) = hJ ε x y := by sorry
