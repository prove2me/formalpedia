-- Prove2me | Theorems.hex_ad.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_gen_ratio
-- name    : GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.val_gen_ratio
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:01:18.134804+00:00
-- url     : https://prove2.me/theorems/add916f6-18a9-5f20-9428-960c1f808cd5
-- title:
--   Fin Local: val gen ratio
-- statement:
--   The Fin Local construction uses the val gen ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordDegreeBoundCharZero.lean#L59-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordDegreeBoundCharZero.lean#L59-L89

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_78.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBoundStatement
import Definitions.hex_8f.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializesStatement
import Definitions.hex_75.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelLocalizationAtPrimeStatement
import Definitions.hex_2c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordValuationBoundLocalStatement
import Definitions.hex_5d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZero
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {K : Type} [Fintype K] {J : K → Type}
  [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω} {L : Type} [Field L]

theorem GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.val_gen_ratio {z : Sp L ⟶ X} {w : (Σ k, J k) → L} (hw : CoordsAt ξ y z w) (hz : genPt ξ ⤳ centre z)
    (a : K → ℤ) {e₀ : Ω} (he₀ : e₀ ≠ 0) (c c₀ : (k : K) → J k) (hc : ∀ k, w ⟨k, c k⟩ ≠ 0)
    (hc₀ : ∀ k, w ⟨k, c₀ k⟩ ≠ 0) :
    ValAt ξ z (gen y a e₀ c / gen y a e₀ c₀) (∏ k, (w ⟨k, c k⟩ / w ⟨k, c₀ k⟩) ^ a k) := by sorry
