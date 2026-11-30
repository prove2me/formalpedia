-- Prove2me | Theorems.hex_c3.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_pull_lie_value
-- name    : GlobalTheory.CompanionTheory.Ar.RootHt.pull_lie_value
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:33:52.759533+00:00
-- url     : https://prove2.me/theorems/c32d76e7-d3a3-5758-b8cd-90c81846ea0c
-- title:
--   Root Ht: pull lie value
-- statement:
--   The Root Ht construction uses the pull lie value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelValueLift.lean#L64-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelValueLift.lean#L64-L84

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_00.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelValueLift
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.LieTangent

theorem GlobalTheory.CompanionTheory.Ar.RootHt.pull_lie_value : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (G : Over X) [GrpObj G]
    (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) (L : Type) [Field L] [NumberField L]
    (z : Sp (𝓞 L) ⟶ X) (σ : L →+* ℂ) (Bc : Type) [AddCommGroup Bc] [Module (𝓞 L) Bc] (MB : LieModel G z Bc) (x : Bc) (e : Li)
    (v : epsAt (spMap (algebraMap (𝓞 L) L) ≫ z) ⟶ G),
    M.ValAt _ e v → MB.Lifts (algebraMap (𝓞 L) L) (𝟙 G.left) x v →
    ∃ v' : epsAt (spMap (σ.comp (algebraMap (𝓞 L) L)) ≫ z) ⟶ G, M.ValAt _ e v' ∧
      MB.Lifts (σ.comp (algebraMap (𝓞 L) L)) (𝟙 G.left) x v' := by sorry
