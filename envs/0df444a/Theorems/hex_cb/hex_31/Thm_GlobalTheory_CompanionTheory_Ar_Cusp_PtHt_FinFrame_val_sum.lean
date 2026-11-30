-- Prove2me | Theorems.hex_cb.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_val_sum
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame.val_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:49:12.558568+00:00
-- url     : https://prove2.me/theorems/cb31117f-097b-5d5f-bc56-3efe0f629f3e
-- title:
--   Fin Frame: val sum
-- statement:
--   The Fin Frame construction uses the val sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartLatticeEigenCompat.lean#L268-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartLatticeEigenCompat.lean#L268-L281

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
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G]
  {Li : Type} [AddCommGroup Li] [Module Ω Li]
variable {F : Type} [Field F] {w : Sp F ⟶ X} {V : Type} [AddCommGroup V] [Module F V]
  {M : LieModel G ξ Li} {ML : LieModel G w V}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame.val_sum (h : genPt ξ ⤳ centre w) {n : ℕ} {a : Fin n → Ω} {r : Fin n → F} {e : Fin n → Li} {x : Fin n → V}
    (ha : ∀ k, ValAt ξ w (a k) (r k)) (he : ∀ k, M.ValAt w (e k) (ML.pt (x k))) :
    M.ValAt w (∑ k, a k • e k) (ML.pt (∑ k, r k • x k)) := by sorry
