-- Prove2me | Theorems.hex_9b.hex_e8.Thm_Formalism_MainNotions_ColumnSystems_Pf_local_fourth_of_order
-- name    : Formalism.MainNotions.ColumnSystems.Pf.local_fourth_of_order
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T03:05:59.774137+00:00
-- url     : https://prove2.me/theorems/9be8b1fe-dc13-5d82-b60e-57ec56a8dc9b
-- title:
--   Pf: local fourth of order
-- statement:
--   The Pf construction uses the local fourth of order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/KeyOne.lean#L133-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/KeyOne.lean#L133-L135

import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
import Definitions.hex_fe.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.ColumnSystems.Pf.local_fourth_of_order (h : LocalOrderBound) : LocalBoundAtIdentity := by sorry
