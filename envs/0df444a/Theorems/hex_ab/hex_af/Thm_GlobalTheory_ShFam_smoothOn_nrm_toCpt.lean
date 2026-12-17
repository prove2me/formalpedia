-- Prove2me | Theorems.hex_ab.hex_af.Thm_GlobalTheory_ShFam_smoothOn_nrm_toCpt
-- name    : GlobalTheory.ShFam.smoothOn_nrm_toCpt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:07:34.872595+00:00
-- url     : https://prove2.me/theorems/abafbc0b-2bf9-5f8c-9b05-32e9889fd9ba
-- title:
--   Sh Fam: smooth On nrm to Cpt
-- statement:
--   The Sh Fam construction uses the smooth On nrm to Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeNormSmooth.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeNormSmooth.lean#L16-L33

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_6f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPullbackToFrameDomainStatement
import Definitions.hex_f2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeNormSmooth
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
open GlobalTheory GlobalTheory.ShFam

theorem GlobalTheory.ShFam.smoothOn_nrm_toCpt : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A)
    (k : s.Comp) (x : ToroidalCompactificationData s) (i : Fin x.m),
    HodgeDomain.SmoothOn fun z : Pt D.what₂.Tau j (N - j) => (x.nrm κ.σ₀ i (s.toCpt L k z) : ℂ) := by sorry
