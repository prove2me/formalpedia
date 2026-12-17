-- Prove2me | Theorems.hex_7b.hex_ec.Thm_GlobalTheory_FlagClsLoc_exists_eq_spMap
-- name    : GlobalTheory.FlagClsLoc.exists_eq_spMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:55:13.130729+00:00
-- url     : https://prove2.me/theorems/7becd861-c079-51f3-b9c6-dd690b1370bd
-- title:
--   Flag Cls Loc: exists eq sp Map
-- statement:
--   The Flag Cls Loc construction uses the exists eq sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCompactificationSeparatedProper.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCompactificationSeparatedProper.lean#L22-L23

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_ce.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagComponentPointLiftValuationRingStatement
import Definitions.hex_dc.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedFramesSpecialiseFlagComponentLocalRingStatement
import Definitions.hex_1d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationPointExtensionStatement
import Definitions.hex_c9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuativeCriterionExtensionStatement
import Definitions.hex_69.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationSeparatedProper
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
noncomputable section
open GlobalTheory GlobalTheory.FlagClsLoc

theorem GlobalTheory.FlagClsLoc.exists_eq_spMap {R R' : Type} [CommRing R] [CommRing R'] (f : Sp R' ⟶ Sp R) : ∃ χ : R →+* R', f = spMap χ := by sorry
