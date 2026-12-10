-- Prove2me | Theorems.hex_8e.hex_f1.Thm_Formalism_L2_GlobalTheoryTheory_LemB_duCount_holds
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.duCount_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T20:42:06.986315+00:00
-- url     : https://prove2.me/theorems/8ef13798-77eb-587f-afd5-bd815b98c022
-- title:
--   Lem B: du Count holds
-- statement:
--   The Lem B construction uses the du Count holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/DuCount.lean#L90-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/DuCount.lean#L90-L102

import Definitions.hex_29.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchOfCoordinatesAndCount
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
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
open MvPolynomial

theorem Formalism.L2.GlobalTheoryTheory.LemB.duCount_holds : ∀ (D : Formalism.BasicNotions.D7) (u : D.what₂.Word), Formalism.L2.Forms.Forms0 D u → Formalism.MainNotions.product_first_zeroth_parts.admS D u →
    DuCount D u := by sorry
