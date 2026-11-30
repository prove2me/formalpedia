-- Prove2me | Theorems.hex_95.hex_a2.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_bdd_of_integral
-- name    : PositivityTheory.Xgn.TorusUniformizationCompact.bdd_of_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:58:36.532+00:00
-- url     : https://prove2.me/theorems/95a2a3d4-d799-589c-ac9d-46787e3e46d8
-- title:
--   Torus Uniformization Compact: bdd of integral
-- statement:
--   The Torus Uniformization Compact construction uses the bdd of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorusUniformizationCompact.lean#L77-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorusUniformizationCompact.lean#L77-L102

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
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
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationCompact
open GlobalTheory.CompanionTheory.Ar.RootHt

theorem PositivityTheory.Xgn.TorusUniformizationCompact.bdd_of_integral {S : Scheme.{0}} {β : Type} {F : Filter β} {p : β → (Sp ℂ ⟶ S)} {U : S.Opens}
    {R : Type} [CommRing R] (φ : R →+* Γ(S, U)) (hφ : ∀ r, φ r ∈ bdd F p U) {t : Γ(S, U)}
    (ht : φ.IsIntegralElem t) : t ∈ bdd F p U := by sorry
