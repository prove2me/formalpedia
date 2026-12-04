-- Prove2me | Theorems.hex_63.hex_95.Thm_GlobalTheory_HeisLineTheta_hasDerivAt_line
-- name    : GlobalTheory.HeisLineTheta.hasDerivAt_line
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:44:31.972483+00:00
-- url     : https://prove2.me/theorems/63957326-829d-5683-8d87-391e80943770
-- title:
--   Heis Line Theta: has Deriv At line
-- statement:
--   The Heis Line Theta construction uses the has Deriv At line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasDerivAtThetaSumHeisenbergLine.lean#L136-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasDerivAtThetaSumHeisenbergLine.lean#L136-L149

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumHeisenbergLine
import Theorems.hex_f5.hex_dc.Thm_GlobalTheory_WeilVacMove_hasDerivAt_line
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory GlobalTheory.HeisLineTheta
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM
variable {F : Type} [Field F] [NumberField F]
variable {W : Type} [AddCommGroup W] [Module (AF F) W] {B : W → W → AF F} {κ : Type} [Fintype κ]

theorem GlobalTheory.HeisLineTheta.hasDerivAt_line (d : Darboux B κ) (ψ : AddChar (AF F) ℂ) (u : W) {Φ Φ' : (κ → AF F) → ℂ}
    (hd : ∀ x, HasDerivAt (fun t : ℝ => d.rho ψ (realAd F t • u) Φ x) (Φ' x) 0) (z : κ → AF F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => d.rho ψ (realAd F s • u) Φ z) (d.rho ψ (realAd F t • u) Φ' z) t := by sorry
