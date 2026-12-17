-- Prove2me | Theorems.hex_c1.hex_d2.Thm_GlobalTheory_ArDegIndep_CloseOther_psd_smul_sub
-- name    : GlobalTheory.ArDegIndep.CloseOther.psd_smul_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:32:34.992931+00:00
-- url     : https://prove2.me/theorems/c1d2f245-555d-5f6e-8601-90b26d278601
-- title:
--   Close Other: psd smul sub
-- statement:
--   The Close Other construction uses the psd smul sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCorrectionConvergesLocally.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCorrectionConvergesLocally.lean#L22-L33

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_b1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparable
import Definitions.hex_d4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidef
import Definitions.hex_8c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionConvergesLocally
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open GlobalTheory.ArDegIndep
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.GradedNorm
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ArDegIndep GlobalTheory.ArDegIndep.CloseOther

theorem GlobalTheory.ArDegIndep.CloseOther.psd_smul_sub {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian) (a : ℝ)
    (h : ∀ v : Fin n → ℂ, (star v ⬝ᵥ N *ᵥ v).re ≤ a * (star v ⬝ᵥ M *ᵥ v).re) : ((a : ℂ) • M - N).PosSemidef := by sorry
