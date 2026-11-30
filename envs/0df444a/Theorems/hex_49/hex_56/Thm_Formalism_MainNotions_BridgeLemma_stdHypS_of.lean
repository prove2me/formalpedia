-- Prove2me | Theorems.hex_49.hex_56.Thm_Formalism_MainNotions_BridgeLemma_stdHypS_of
-- name    : Formalism.MainNotions.BridgeLemma.stdHypS_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:57.043344+00:00
-- url     : https://prove2.me/theorems/49564c08-d6a1-558f-86e8-b241e7d8c32f
-- title:
--   Bridge Lemma: std Hyp S of
-- statement:
--   The Bridge Lemma construction uses the std Hyp S of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L670-L675
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L670-L675

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.BridgeLemma.stdHypS_of (Cg cb Cu cT CT C0 Ch Cβ : ℝ) (hCl : 8 ≤ sCl Fm) (hCh : 0 ≤ Ch) (hβ : 2 ≤ Cβ) (hu : Cu ≤ Cβ)
    (hT : CT ≤ Cβ * Ch) (hg : 1 / 8 + 2 * Cg ≤ Cβ * Ch) : PX.StdHypS Fm Cg cb Cu cT CT C0 Ch Cβ := by sorry
