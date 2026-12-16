-- Prove2me | Theorems.hex_7d.hex_b9.Thm_GlobalTheory_CompanionTheory_RenumDS_stab_ren
-- name    : GlobalTheory.CompanionTheory.RenumDS.stab_ren
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:00:54.607481+00:00
-- url     : https://prove2.me/theorems/7db9f53a-d3f5-5b0e-9a91-12e1260ba297
-- title:
--   Renum DS: stab ren
-- statement:
--   The Renum DS construction uses the stab ren property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ContinuousUnitsRenSymm.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ContinuousUnitsRenSymm.lean#L93-L98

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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ε ε₁ : Fin n → Bool} {r : Equiv.Perm (Fin n)} {τ τ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.CompanionTheory.RenumDS.stab_ren (hε : ε₁ = ε ∘ r) (hτ : ∀ g, τ' g = τ (ren r g)) {S : Submodule ℂ H}
    (h : IsKStableOn ε₁ τ S) : IsKStableOn ε τ' S := by sorry
