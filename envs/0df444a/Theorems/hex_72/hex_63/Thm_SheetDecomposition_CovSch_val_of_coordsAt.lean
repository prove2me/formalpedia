-- Prove2me | Theorems.hex_72.hex_63.Thm_SheetDecomposition_CovSch_val_of_coordsAt
-- name    : SheetDecomposition.CovSch.val_of_coordsAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:01:19.830639+00:00
-- url     : https://prove2.me/theorems/72635517-a925-51d9-a860-b084e7aaa08e
-- title:
--   Cov Sch: val of coords At
-- statement:
--   The Cov Sch construction uses the val of coords At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsSch.lean#L166-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsSch.lean#L166-L171

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.CovSch
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
variable {X Y : Scheme.{0}} {F : Type} [Field F]
variable {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}
variable {z : Sp ℂ ⟶ X}
variable {K : Type} {J : K → Type} {y : (Σ k, J k) → Ω}

theorem SheetDecomposition.CovSch.val_of_coordsAt (c : ∀ k, J k) {w : (Σ k, J k) → ℂ} (hw : CoordsAt ξ y z w) (hw1 : ∀ k, w ⟨k, c k⟩ = 1)
    (s : Σ k, J k) : ValAt ξ z (y s / y ⟨s.1, c s.1⟩) (w s) := by sorry
