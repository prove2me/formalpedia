-- Prove2me | Theorems.hex_a7.hex_32.Thm_Formalism_L2_GlobalTheoryTheory_LemB_second_branch_of_coordinates_and_count
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.second_branch_of_coordinates_and_count
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:04:48.2727+00:00
-- url     : https://prove2.me/theorems/a7328956-b8a3-53b9-aa52-b99748ad5974
-- title:
--   Lem B: second branch of coordinates and count
-- statement:
--   The Lem B construction uses the second branch of coordinates and count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/SecondBranchOfCoordinatesAndCount.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/SecondBranchOfCoordinatesAndCount.lean#L44-L49

import Definitions.hex_31.hex_be.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_CrdLBwLe
import Definitions.hex_85.hex_e9.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkTied
import Definitions.hex_29.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchOfCoordinatesAndCount
import Theorems.hex_a1.hex_d3.Thm_Formalism_L2_G_Triv_admS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases

theorem Formalism.L2.GlobalTheoryTheory.LemB.second_branch_of_coordinates_and_count (hC : ∀ (D : D7) (u : D.what₂.Word), SecondBranchCoordinates D u)
    (hd : ∀ (D : D7) (u : D.what₂.Word), Forms0 D u → admS D u → DuCount D u) :
    ∀ (D : D7) (u : D.what₂.Word), Formalism.MainNotions.RT.SecondBranchIntegralityUnderForms D u := by sorry
