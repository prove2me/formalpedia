-- Prove2me | Theorems.hex_b9.hex_ef.Thm_GlobalTheory_ArLieBase_exists_norm_eq_pi
-- name    : GlobalTheory.ArLieBase.exists_norm_eq_pi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:58:01.123964+00:00
-- url     : https://prove2.me/theorems/b9ef8a57-21a9-57b5-ab25-1591395646db
-- title:
--   Ar Lie Base: exists norm eq pi
-- statement:
--   The Ar Lie Base construction uses the exists norm eq pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentBasisLatticePresentation.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentBasisLatticePresentation.lean#L23-L30

import Mathlib
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_0e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisLatticePresentation
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArLieBase

theorem GlobalTheory.ArLieBase.exists_norm_eq_pi {m : ℕ} {C : Type} [NormedAddCommGroup C] (f : Fin m → C) (hf : 0 < ‖f‖) :
    ∃ k₀, ‖f k₀‖ = ‖f‖ ∧ ∀ k, ‖f k‖ ≤ ‖f k₀‖ := by sorry
