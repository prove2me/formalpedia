-- Prove2me | Theorems.hex_c4.hex_4c.Thm_DifferentiableLines_CellsProj_smooth_C
-- name    : DifferentiableLines.CellsProj.smooth_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:56:29.509472+00:00
-- url     : https://prove2.me/theorems/c44cd4b4-c8f4-5231-8512-5cd55cb42c3a
-- title:
--   Cells Proj: smooth C
-- statement:
--   The Cells Proj construction uses the smooth C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/FlagEmbeddingAtlasProjective.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/FlagEmbeddingAtlasProjective.lean#L50-L54

import Definitions.hex_cd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellFrameChangeTriangular
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_fb.hex_1e.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_FlagEmbeddingAtlasProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open Limits
open DifferentiableLines DifferentiableLines.CellsProj

theorem DifferentiableLines.CellsProj.smooth_C (R σ : Type) [CommRing R] [Finite σ] :
    SmoothOfRelativeDimension (Nat.card σ) (spMap (MvPolynomial.C : R →+* MvPolynomial σ R)) := by sorry
