-- Prove2me | Theorems.hex_74.hex_5b.Thm_CoverDenseAlt_Met_co_iff
-- name    : CoverDenseAlt.Met.co_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:23:01.399068+00:00
-- url     : https://prove2.me/theorems/745b901f-df01-5edc-a954-b18c184916e1
-- title:
--   Met: co iff
-- statement:
--   The Met construction uses the co iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/FrameBasis.lean#L144-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/FrameBasis.lean#L144-L158

import Definitions.hex_44.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRing
import Definitions.hex_74.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFrameSpecializes
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_db.hex_1c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_FrameBasis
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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Met
open GlobalTheory.CompanionTheory.Ar.RootHt
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G]
  {Li : Type} [AddCommGroup Li] [Module Ω Li] {r : ℕ}

theorem CoverDenseAlt.Met.co_iff (M : LieModel G ξ Li) (B : Fin r → Li) (z : Sp ℂ ⟶ X) {V : Type} [AddCommGroup V] [Module ℂ V]
    (Mz : LieModel G z V) (β : Module.Basis (Fin r) ℂ V) (hβ : ∀ i u, M.ValAt z (B i) (Mz.pt u) ↔ u = β i)
    (u : V) (c : Fin r → ℂ) : Co M B z (Mz.pt u) c ↔ c = β.repr u := by sorry
