-- Prove2me | Theorems.hex_81.hex_82.Thm_GlobalTheory_T_star_depth_twisted_galois
-- name    : GlobalTheory.T.star_depth_twisted_galois
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:40:46.136515+00:00
-- url     : https://prove2.me/theorems/8182d8ea-0790-5e8a-acfd-693139274366
-- title:
--   T: star depth twisted galois
-- statement:
--   The T construction uses the star depth twisted galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/StarDepthTwistedGaloisStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/StarDepthTwistedGaloisStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9a.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthTwistedGalois
import Definitions.hex_7f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionDepthHostFixingAutInvariant
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_31.hex_eb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthTwistedGaloisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.star_depth_twisted_galois : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (ψ w : InvFun O), IsTwG w0 ψ → IsTwG w0 w → IsTwG w0 (starDepth bar ψ w) := by sorry
