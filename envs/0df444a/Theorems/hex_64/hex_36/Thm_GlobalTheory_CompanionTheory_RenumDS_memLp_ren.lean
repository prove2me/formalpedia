-- Prove2me | Theorems.hex_64.hex_36.Thm_GlobalTheory_CompanionTheory_RenumDS_memLp_ren
-- name    : GlobalTheory.CompanionTheory.RenumDS.memLp_ren
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:01:40.772025+00:00
-- url     : https://prove2.me/theorems/643680ca-9699-51d8-bed1-09bb6838c7c6
-- title:
--   Renum DS: mem Lp ren
-- statement:
--   The Renum DS construction uses the mem Lp ren property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ContinuousUnitsRenSymm.lean#L281-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ContinuousUnitsRenSymm.lean#L281-L292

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
open MeasureTheory
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RenumDS.memLp_ren (ε : Fin n → Bool) (r : Equiv.Perm (Fin n)) {f : Formalism.REAL.UJ (ε ∘ r) → ℂ}
    (h : MemLp f 2 (Formalism.REAL.muG (ε ∘ r))) : MemLp (f ∘ ujRen ε r) 2 (Formalism.REAL.muG ε) := by sorry
