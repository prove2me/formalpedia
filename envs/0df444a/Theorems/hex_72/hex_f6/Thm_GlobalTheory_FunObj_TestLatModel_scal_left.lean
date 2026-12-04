-- Prove2me | Theorems.hex_72.hex_f6.Thm_GlobalTheory_FunObj_TestLatModel_scal_left
-- name    : GlobalTheory.FunObj.TestLatModel.scal_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:42:30.065886+00:00
-- url     : https://prove2.me/theorems/72f647e1-fef0-54d2-b4e1-86a75477e4df
-- title:
--   Test Lat Model: scal left
-- statement:
--   The Test Lat Model construction uses the scal left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTestLatUnique.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTestLatUnique.lean#L43-L50

import Mathlib
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_3c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClPlusAndExistsCoords
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV Formalism.UG Formalism.IndefR
open GlobalTheory.ChiGrid GlobalTheory.TestLat GlobalTheory.CoefModel
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.TestLatModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GlobalTheory.ChiGrid.GridData L sc}

theorem GlobalTheory.FunObj.TestLatModel.scal_left {θ : InfFam D} (hθ : IsInfFam θ) (ξ : Module.Dual ℂ (VV ℂ (LaP G))) (Ψ : GLf G → WtSp G)
    (hΨ : ∀ γ g, Ψ (ratIn G γ * g) = rhoW G γ (Ψ g)) (γ : GQ (Xp G)) (γE : UR D.sp.cm (Xp G).gram)
    (h : Bridge.IsRatMat (Xp G) γ γE.1) (x : GA D (Xp G)) : scal θ ξ Ψ (γ.1 * x) = scal θ ξ Ψ x := by sorry
