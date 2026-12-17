-- Prove2me | Theorems.hex_5e.hex_24.Thm_GlobalTheory_PairCovRat_lineAdl_D
-- name    : GlobalTheory.PairCovRat.lineAdl_D
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:00:32.045163+00:00
-- url     : https://prove2.me/theorems/5e240305-6bf4-5729-be6e-10115604fb2b
-- title:
--   Pair Cov Rat: line Adl D
-- statement:
--   The Pair Cov Rat construction uses the line Adl D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverHodgeComparison.lean#L334-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverHodgeComparison.lean#L334-L345

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_f8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticBundleGenericFibreData
import Definitions.hex_66.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRootTransitionFactors
import Definitions.hex_6d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSectionLiftsLocally
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_10.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverHodgeComparison
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairCovRat
open GlobalTheory.FlagCovDivCore

theorem GlobalTheory.PairCovRat.lineAdl_D {D : D7} (O : Setup D) (R : ℝ) (c : O.s.Comp) (σ : D.host.E →+* ℂ) (i : Fin (O.S.Dw.mult σ))
    (st : ((D.host.E →+* ℂ) × ℕ) ⊕ ℕ) (h : letterOf O.S.Dw st = some ⟨σ, i⟩) :
    (lineAdl O R c st 1).D = (O.Φ.C c).gr σ i := by sorry
