-- Prove2me | Theorems.hex_c8.hex_c2.Thm_PI_SchurPlaces_schurCoreA_of
-- name    : PI.SchurPlaces.schurCoreA_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:46:12.399653+00:00
-- url     : https://prove2.me/theorems/c8c2405e-62a9-54a5-8242-51d29d564466
-- title:
--   Schur Places: schur Core A of
-- statement:
--   The Schur Places construction uses the schur Core A of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ClmEqZeroOfSpan.lean#L132-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ClmEqZeroOfSpan.lean#L132-L220

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_d7.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClmEqZeroOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Matrix Formalism.MainNotions.S
open PI PI.SchurPlaces

theorem PI.SchurPlaces.schurCoreA_of (h7 : Formalism.MainNotions.NonGenericAndKTwoTheorems.adm7) : SchurCoreA := by sorry
