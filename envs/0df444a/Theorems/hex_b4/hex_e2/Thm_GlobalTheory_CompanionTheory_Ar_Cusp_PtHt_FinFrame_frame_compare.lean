-- Prove2me | Theorems.hex_b4.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_frame_compare
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame.frame_compare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:55:18.276412+00:00
-- url     : https://prove2.me/theorems/b4e27a2e-a2a8-4e18-a53a-6f41ba3f4eb4
-- title:
--   Fin Frame: frame compare
-- statement:
--   The Fin Frame construction uses the frame compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartLatticeEigenCompat.lean#L69-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartLatticeEigenCompat.lean#L69-L106

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Definitions.hex_3c.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLatticeEigenCompat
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame.frame_compare (hξ : IsCptGen ξ) {F : Type} [Field F] (w : Sp F ⟶ X) (h : genPt ξ ⤳ centre w)
    (Vl : Lat ξ E) {m : ℕ} {s b : Fin m → E}
    (hs : Vl.IsFrameAt s ⟨centre w, h⟩) (hb : Vl.IsFrameAt b ⟨centre w, h⟩) :
    ∃ (T' : Matrix (Fin m) (Fin m) Ω) (T : Matrix (Fin m) (Fin m) F),
      (∀ k, b k = ∑ k', T' k' k • s k') ∧ (∀ i j, ValAt ξ w (T' i j) (T i j)) ∧ T.det ≠ 0 := by sorry
