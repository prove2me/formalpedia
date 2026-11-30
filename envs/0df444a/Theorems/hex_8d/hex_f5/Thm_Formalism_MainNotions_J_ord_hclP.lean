-- Prove2me | Theorems.hex_8d.hex_f5.Thm_Formalism_MainNotions_J_ord_hclP
-- name    : Formalism.MainNotions.J.ord_hclP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:09:47.489165+00:00
-- url     : https://prove2.me/theorems/8df5dc6a-b40a-51d5-905a-06c921bc6dad
-- title:
--   J: ord hcl P
-- statement:
--   The J construction uses the ord hcl P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLc.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLc.lean#L18-L25

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_eb.hex_1e.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.GlobalTheoryTheory

theorem Formalism.MainNotions.J.ord_hclP (e l : ℕ) (hl : l.Prime) (h2 : l ≠ 2) :
    orderOf (LocalQuadraticParts.hclP e l) = ordH (hOf e l) := by sorry
