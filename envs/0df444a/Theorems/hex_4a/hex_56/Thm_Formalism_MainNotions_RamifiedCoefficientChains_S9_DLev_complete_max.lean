-- Prove2me | Theorems.hex_4a.hex_56.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DLev_complete_max
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.DLev.complete_max
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:54:58.803138+00:00
-- url     : https://prove2.me/theorems/4a56a20d-c8e7-5e22-a3a1-d87c67562da6
-- title:
--   DLev: complete max
-- statement:
--   The DLev construction uses the complete max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CompleteMax.lean#L57-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CompleteMax.lean#L57-L140

import Mathlib
import Definitions.hex_47.hex_b8.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfWachHypotheses
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_53.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DLev
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc IsLocalRing
set_option maxHeartbeats 800000

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.DLev.complete_max {l : ℕ} [Fact l.Prime] (LL : FinExt l) :
    IsAdicComplete (IsLocalRing.maximalIdeal ↥(OL LL)) ↥(OL LL) := by sorry
