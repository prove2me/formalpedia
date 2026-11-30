-- Prove2me | Theorems.hex_d0.hex_b5.Thm_PositivityTheory_Xgn_IntegralClosedSubscheme_le_ker
-- name    : PositivityTheory.Xgn.IntegralClosedSubscheme.le_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:57:08.773032+00:00
-- url     : https://prove2.me/theorems/d0b5d37c-cb90-5d5a-a02f-9f5509d68c68
-- title:
--   Integral Closed Subscheme: le ker
-- statement:
--   The Integral Closed Subscheme construction uses the le ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsIntegralClosedSubscheme.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsIntegralClosedSubscheme.lean#L26-L42

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_99.hex_2a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsIntegralClosedSubscheme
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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.IntegralClosedSubscheme

theorem PositivityTheory.Xgn.IntegralClosedSubscheme.le_ker {S Y : Scheme.{0}} (Z : TopologicalSpace.Closeds S) (g : Y ⟶ S) [QuasiCompact g]
    [AlgebraicGeometry.IsReduced Y] (h : Set.range g ⊆ Z) :
    Scheme.IdealSheafData.vanishingIdeal Z ≤ g.ker := by sorry
