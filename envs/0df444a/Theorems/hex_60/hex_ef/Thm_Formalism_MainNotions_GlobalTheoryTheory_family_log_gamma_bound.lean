-- Prove2me | Theorems.hex_60.hex_ef.Thm_Formalism_MainNotions_GlobalTheoryTheory_family_log_gamma_bound
-- name    : Formalism.MainNotions.GlobalTheoryTheory.family_log_gamma_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:00:05.149361+00:00
-- url     : https://prove2.me/theorems/60efd2e4-2ce6-5c6f-af19-84f1a4c35589
-- title:
--   Global Theory Theory: family log gamma bound
-- statement:
--   The Global Theory Theory construction uses the family log gamma bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L522-L535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L522-L535

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.GlobalTheoryTheory.family_log_gamma_bound {eps : ℝ} (Fm : FamP eps) : StandardLattice.FamilyLogGammaBound Fm := by sorry
