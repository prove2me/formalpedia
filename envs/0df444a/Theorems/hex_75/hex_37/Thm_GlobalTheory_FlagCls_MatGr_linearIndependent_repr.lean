-- Prove2me | Theorems.hex_75.hex_37.Thm_GlobalTheory_FlagCls_MatGr_linearIndependent_repr
-- name    : GlobalTheory.FlagCls.MatGr.linearIndependent_repr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:20:12.719581+00:00
-- url     : https://prove2.me/theorems/753763f6-2f38-5b72-be7d-0e514933473c
-- title:
--   Mat Gr: linear Independent repr
-- statement:
--   The Mat Gr construction uses the linear Independent repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagMatrixGradedQuotient.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagMatrixGradedQuotient.lean#L18-L37

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_16.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixGradedQuotient
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open GlobalTheory.FlagCls
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.FlagCls GlobalTheory.FlagCls.MatGr
open Limits

theorem GlobalTheory.FlagCls.MatGr.linearIndependent_repr {R N K : Type} [CommRing R] [AddCommGroup N] [Module R N] [Field K]
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : Module.Basis ι R N) (b' : Module.Basis κ R N) (φ : R →+* K) :
    LinearIndependent K fun k j => φ (b.repr (b' k) j) := by sorry
