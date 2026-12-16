-- Prove2me | Theorems.hex_77.hex_da.Thm_GlobalTheory_CompanionTheory_RenumDS_ren_diag
-- name    : GlobalTheory.CompanionTheory.RenumDS.ren_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:12:22.254816+00:00
-- url     : https://prove2.me/theorems/77dabf58-f068-5478-a7a0-4b8351c4b885
-- title:
--   Renum DS: ren diag
-- statement:
--   The Renum DS construction uses the ren diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ContinuousUnitsRenSymm.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ContinuousUnitsRenSymm.lean#L34-L35

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
import Definitions.hex_8c.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_ExistsExpUnitary
import Definitions.hex_95.hex_3e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContinuousUnitsRenSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset PI.UpqRep
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RenumDS
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RenumDS.ren_diag (r : Equiv.Perm (Fin n)) (d : Fin n → ℂ) : ren r (diagonal d) = diagonal (d ∘ r) := by sorry
