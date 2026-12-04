-- Prove2me | Theorems.hex_c1.hex_34.Thm_Formalism_MainNotions_RT_lemma_B_second_branch_of_length
-- name    : Formalism.MainNotions.RT.lemma_B_second_branch_of_length
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:44:56.291736+00:00
-- url     : https://prove2.me/theorems/c1344af8-0ff0-5ba9-9b70-02d47de9add7
-- title:
--   RT: lemma B second branch of length
-- statement:
--   The RT construction uses the lemma B second branch of length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LemmaBSecondBranchOfLength.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LemmaBSecondBranchOfLength.lean#L70-L73

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_4c.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_LemmaBSecondBranchOfLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Classical

theorem Formalism.MainNotions.RT.lemma_B_second_branch_of_length (D : D7) (u : D.what₂.Word) (hT : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.FormsCompatible D u ∧ product_first_zeroth_parts.admS D u)
    (h : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.SeenPlaceLatticeLengthFormula D u) : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.SecondBranchInclusionLength D u := by sorry
