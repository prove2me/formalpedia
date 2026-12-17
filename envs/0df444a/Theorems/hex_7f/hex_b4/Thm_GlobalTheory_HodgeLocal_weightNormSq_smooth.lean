-- Prove2me | Theorems.hex_7f.hex_b4.Thm_GlobalTheory_HodgeLocal_weightNormSq_smooth
-- name    : GlobalTheory.HodgeLocal.weightNormSq_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:33:09.807668+00:00
-- url     : https://prove2.me/theorems/7fb44003-d51d-5ea9-b31c-297039b1fb2c
-- title:
--   Hodge Local: weight Norm Sq smooth
-- statement:
--   The Hodge Local construction uses the weight Norm Sq smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorGeneratorDominantRoot.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorGeneratorDominantRoot.lean#L42-L51

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_07.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormula
import Definitions.hex_e1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExponentsGeneratingDivisorAtPointStatement
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratorDominantRoot
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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

theorem GlobalTheory.HodgeLocal.weightNormSq_smooth (n : ℕ) (ι : Type) [Fintype ι] (m : ℕ) (U : Set (ι → ℂ))
    (H : (ι → ℂ) → Matrix (Fin m) (Fin m) ℂ) (Y : Set (Fin n → ℂ)) (π : (Fin n → ℂ) → ι → ℂ)
    (A : (Fin n → ℂ) → Matrix (Fin m) (Fin m) ℂ) (lam : Fin m → ℝ) (y : Fin n → ℂ)
    (hH : GlobalTheory.HermFrame.IsPosFrame U H) (hA : GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.IsFlagFamily Y U π A) (hy : y ∈ Y) :
    ContDiffAt ℝ 2 (GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.weightNormSq H π A lam) y ∧ 0 < GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.weightNormSq H π A lam y := by sorry
