-- Prove2me | Theorems.hex_6a.hex_ff.Thm_GlobalTheory_ArDegIndep_phR_eq_psiOf
-- name    : GlobalTheory.ArDegIndep.phR_eq_psiOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:43:22.454026+00:00
-- url     : https://prove2.me/theorems/6affb824-d9ce-5a34-b8c5-e5ae7463fd85
-- title:
--   Ar Deg Indep: ph R eq psi Of
-- statement:
--   The Ar Deg Indep construction uses the ph R eq psi Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChgEqChgWith.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChgEqChgWith.lean#L22-L29

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.ArDegIndep
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad

theorem GlobalTheory.ArDegIndep.phR_eq_psiOf {D : D7} {O : Setup D} {A : SlopeTestRemainingChoices O.Y} {T : Real0 O.Y} {H : Ht O.Y} (h : O.Reads A T H)
    {x : GlobalTheory.ShFam.ToroidalCompactificationData O.s} {P : PolOf x O.Φ} (hC : O.CoreWith x P) {R : ℝ} (hR : 2 ≤ R) (u : Wt O.Y)
    (c : O.Y.Comp) : (T.F c).phR R u = psiOf h x R u c := by sorry
