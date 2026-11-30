-- Prove2me | Theorems.hex_6f.hex_1d.Thm_SheetDecomposition_CovSch_coordsAt_of_val
-- name    : SheetDecomposition.CovSch.coordsAt_of_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:58:08.671252+00:00
-- url     : https://prove2.me/theorems/6f1d585d-f8ed-5606-8c72-9c152733e367
-- title:
--   Cov Sch: coords At of val
-- statement:
--   The Cov Sch construction uses the coords At of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsSch.lean#L153-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsSch.lean#L153-L164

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

theorem SheetDecomposition.CovSch.coordsAt_of_val (c : ∀ k, J k) (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) {w : (Σ k, J k) → ℂ}
    (hw : ∀ s, ValAt ξ z (y s / y ⟨s.1, c s.1⟩) (w s)) (hw1 : ∀ k, w ⟨k, c k⟩ = 1) : CoordsAt ξ y z w := by sorry
