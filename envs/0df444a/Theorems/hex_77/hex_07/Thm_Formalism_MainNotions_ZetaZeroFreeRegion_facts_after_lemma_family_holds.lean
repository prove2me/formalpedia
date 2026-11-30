-- Prove2me | Theorems.hex_77.hex_07.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_facts_after_lemma_family_holds
-- name    : Formalism.MainNotions.ZetaZeroFreeRegion.facts_after_lemma_family_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:10:24.617976+00:00
-- url     : https://prove2.me/theorems/7707eb4a-c8d5-5249-a730-e8fe4b6d3c71
-- title:
--   Zeta Zero Free Region: facts after lemma family holds
-- statement:
--   The Zeta Zero Free Region construction uses the facts after lemma family holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L34-L36

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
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

theorem Formalism.MainNotions.ZetaZeroFreeRegion.facts_after_lemma_family_holds (Fm : DFamP) (ε0 : ℝ) : ZetaZeroFreeRegion.FamilyFactsAfterLemmaOneTwo Fm ε0 := by sorry
