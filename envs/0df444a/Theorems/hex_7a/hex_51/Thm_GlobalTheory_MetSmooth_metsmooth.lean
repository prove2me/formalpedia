-- Prove2me | Theorems.hex_7a.hex_51.Thm_GlobalTheory_MetSmooth_metsmooth
-- name    : GlobalTheory.MetSmooth.metsmooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:49:04.215573+00:00
-- url     : https://prove2.me/theorems/7a510574-d0f1-5888-86d8-452af4e2004a
-- title:
--   Met Smooth: metsmooth
-- statement:
--   The Met Smooth construction uses the metsmooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricsSmooth.lean#L46-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricsSmooth.lean#L46-L86

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_c7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramSmoothOfHolomorphicFramesStatement
import Definitions.hex_ee.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricPullbackGramAndInvarianceStatement
import Definitions.hex_85.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDomainCoordinatesHolomorphicStatement
import Definitions.hex_3b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricsSmooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
open GlobalTheory.MetSmooth

theorem GlobalTheory.MetSmooth.metsmooth : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp) (x : ToroidalCompactificationData s) (t : D.what₂.Tau), (∀ a b, HodgeDomain.SmoothOn fun z : Pt D.what₂.Tau j (N - j) => x.metW L k z t a b) ∧ ∀ a b, HodgeDomain.SmoothOn fun z : Pt D.what₂.Tau j (N - j) => x.metOm L k z t a b := by sorry
