-- Prove2me | Theorems.hex_6f.hex_6e.Thm_GlobalTheory_T_hodge_norm_smooth
-- name    : GlobalTheory.T.hodge_norm_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:52:19.085099+00:00
-- url     : https://prove2.me/theorems/6f6eec80-26a9-54cd-84cc-a5c2338db81b
-- title:
--   T: hodge norm smooth
-- statement:
--   The T construction uses the hodge norm smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeNormSmoothStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeNormSmoothStatement.lean#L11-L12

import Mathlib
import Definitions.hex_f2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeNormSmooth
import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_9e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeNormSmoothStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodge_norm_smooth : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp) (x : ToroidalCompactificationData s) (i : Fin x.m), HodgeDomain.SmoothOn fun z : Pt D.what₂.Tau j (N - j) => (x.nrm κ.σ₀ i (s.toCpt L k z) : ℂ) := by sorry
