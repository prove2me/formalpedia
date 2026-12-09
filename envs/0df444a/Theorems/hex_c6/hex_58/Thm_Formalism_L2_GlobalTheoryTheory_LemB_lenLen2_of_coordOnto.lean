-- Prove2me | Theorems.hex_c6.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_LemB_lenLen2_of_coordOnto
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.lenLen2_of_coordOnto
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T19:07:54.241296+00:00
-- url     : https://prove2.me/theorems/c65848b2-41dc-562d-8782-46a371f87089
-- title:
--   Lem B: len Len2 of coord Onto
-- statement:
--   The Lem B construction uses the len Len2 of coord Onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/SecondBranchOfCoordinatesAndCount.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/SecondBranchOfCoordinatesAndCount.lean#L36-L42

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

theorem Formalism.L2.GlobalTheoryTheory.LemB.lenLen2_of_coordOnto {D : D7} {u : D.what₂.Word} (T : Forms0 D u) (hA : admS D u) (hC : SecondBranchCoordinates D u)
    (hd : DuCount D u) : SeenPlaceLatticeLengthFormula D u := by sorry
