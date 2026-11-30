-- Prove2me | Theorems.hex_d9.hex_c8.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_mem_bdd
-- name    : PositivityTheory.Xgn.TorusUniformizationCompact.mem_bdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:58:40.119759+00:00
-- url     : https://prove2.me/theorems/d9c8c86b-e34a-59be-a953-67d9c8c832ad
-- title:
--   Torus Uniformization Compact: mem bdd
-- statement:
--   The Torus Uniformization Compact construction uses the mem bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorusUniformizationCompact.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorusUniformizationCompact.lean#L65-L66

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

theorem PositivityTheory.Xgn.TorusUniformizationCompact.mem_bdd {S : Scheme.{0}} {β : Type} {F : Filter β} {p : β → (Sp ℂ ⟶ S)} {U : S.Opens} {t : Γ(S, U)} :
    t ∈ bdd F p U ↔ ∃ C : ℝ, ∀ᶠ i in F, ∀ h : centre (p i) ∈ U, ‖ev U (p i) h t‖ ≤ C := by sorry
