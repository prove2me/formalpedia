-- Prove2me | Theorems.hex_ca.hex_dc.Thm_GlobalTheory_ProperPoints_stdPart_constBdd
-- name    : GlobalTheory.ProperPoints.stdPart_constBdd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:58.78562+00:00
-- url     : https://prove2.me/theorems/cadc5e4a-626a-500b-a2fd-337125f61ad6
-- title:
--   Proper Points: std Part const Bdd
-- statement:
--   The Proper Points construction uses the std Part const Bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompactSpacePts.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompactSpacePts.lean#L92-L93

import Mathlib
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_a9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactSpacePts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Points
open GlobalTheory GlobalTheory.ProperPoints
variable {I F : Type} [NormedField F] (𝒰 : Ultrafilter I)
variable [ProperSpace F]

theorem GlobalTheory.ProperPoints.stdPart_constBdd (a : F) : stdPart 𝒰 F (constBdd 𝒰 F a) = a := by sorry
