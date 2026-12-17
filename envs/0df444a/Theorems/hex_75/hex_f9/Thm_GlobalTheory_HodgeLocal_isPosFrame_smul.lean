-- Prove2me | Theorems.hex_75.hex_f9.Thm_GlobalTheory_HodgeLocal_isPosFrame_smul
-- name    : GlobalTheory.HodgeLocal.isPosFrame_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:29:00.701593+00:00
-- url     : https://prove2.me/theorems/75f9d58e-ae1c-5433-8168-ab7443bf56d4
-- title:
--   Hodge Local: is Pos Frame smul
-- statement:
--   The Hodge Local construction uses the is Pos Frame smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorGeneratorDominantRoot.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorGeneratorDominantRoot.lean#L18-L23

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_07.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormula
import Definitions.hex_e1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExponentsGeneratingDivisorAtPointStatement
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratorDominantRoot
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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.AnForm.M GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam
open Filter Topology
open GlobalTheory GlobalTheory.HodgeLocal
open scoped ComplexOrder
open Matrix GlobalTheory.HermFrame

theorem GlobalTheory.HodgeLocal.isPosFrame_smul {ι : Type} [Fintype ι] {m : Type} [Fintype m] [DecidableEq m] {U : Set (ι → ℂ)}
    {H : (ι → ℂ) → Matrix m m ℂ} (h : IsPosFrame U H) {a : ℝ} (ha : 0 < a) :
    IsPosFrame U (fun x => (a : ℂ) • H x) := by sorry
