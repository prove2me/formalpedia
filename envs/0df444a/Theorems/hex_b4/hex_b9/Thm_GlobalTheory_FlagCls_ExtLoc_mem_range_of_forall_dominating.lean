-- Prove2me | Theorems.hex_b4.hex_b9.Thm_GlobalTheory_FlagCls_ExtLoc_mem_range_of_forall_dominating
-- name    : GlobalTheory.FlagCls.ExtLoc.mem_range_of_forall_dominating
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:28:57.263889+00:00
-- url     : https://prove2.me/theorems/b4b931e5-e954-504d-b104-714d05ddefb7
-- title:
--   Ext Loc: mem range of forall dominating
-- statement:
--   The Ext Loc construction uses the mem range of forall dominating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuativeCriterionExtension.lean#L21-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuativeCriterionExtension.lean#L21-L46

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_3c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuativeCriterionExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open GlobalTheory GlobalTheory.FlagCls GlobalTheory.FlagCls.ExtLoc

theorem GlobalTheory.FlagCls.ExtLoc.mem_range_of_forall_dominating (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (s : K)
    (h : ∀ V : ValuationSubring K, LocalSubring.range (algebraMap R K) ≤ V.toLocalSubring → s ∈ V) :
    s ∈ (algebraMap R K).range := by sorry
