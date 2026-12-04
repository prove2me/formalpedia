-- Prove2me | Theorems.hex_98.hex_e1.Thm_GlobalTheory_FunObj_TestLatModel_pair_rhoW
-- name    : GlobalTheory.FunObj.TestLatModel.pair_rhoW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:50:59.622433+00:00
-- url     : https://prove2.me/theorems/98e184dc-3e18-5d45-8f2f-576d1d0d987f
-- title:
--   Test Lat Model: pair rho W
-- statement:
--   The Test Lat Model construction uses the pair rho W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTestLatUnique.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTestLatUnique.lean#L52-L68

import Mathlib
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_3c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClPlusAndExistsCoords
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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

theorem GlobalTheory.FunObj.TestLatModel.pair_rhoW (γ : UR D.sp.cm (Xp G).gram) (x y : WtSp G) :
    pairK (LaP G) (gramKd (emb D) (Xp G).gram) (rhoW G γ x) (rhoW G γ y) = pairK (LaP G) (gramKd (emb D) (Xp G).gram) x y := by sorry
