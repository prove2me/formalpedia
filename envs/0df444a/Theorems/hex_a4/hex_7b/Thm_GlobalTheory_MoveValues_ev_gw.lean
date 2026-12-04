-- Prove2me | Theorems.hex_a4.hex_7b.Thm_GlobalTheory_MoveValues_ev_gw
-- name    : GlobalTheory.MoveValues.ev_gw
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:49:07.650057+00:00
-- url     : https://prove2.me/theorems/a47b34c0-2248-55d3-bad4-fd82e8cd79d3
-- title:
--   Move Values: ev gw
-- statement:
--   The Move Values construction uses the ev gw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrMoveValues.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrMoveValues.lean#L44-L47

import Mathlib
import Definitions.hex_c4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryOfSabMap
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Definitions.hex_5e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnitGramFrameBorelChange
import Definitions.hex_c0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CabsDiagEqOne
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_UnitFramesGeneratorRatioModulusOne
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrMoveValues
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.LevelCusp
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
open GlobalTheory GlobalTheory.MoveValues
open GlobalTheory.MoveCalc
variable {X Y Y' : Scheme.{0}} {L : LB X} {F : X ⟶ X}

theorem GlobalTheory.MoveValues.ev_gw (w : LB.Iso L (L.pull F)) (p : Sp ℂ ⟶ X) {i j : L.ι} (hi : F (p cpt) ∈ L.U i) (hj : p cpt ∈ L.U j) :
    ev (gw w p cpt i j).val =
      valAt' p ((LB.div (L.pull F) L).U ((fun _ => i), j)) (w.s ((fun _ => i), j)).val := by sorry
