-- Prove2me | Theorems.hex_b3.hex_7e.Thm_UpperTheory_Lit_Bur_Gap_fit_gap
-- name    : UpperTheory.Lit.Bur.Gap.fit_gap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:39:46.270673+00:00
-- url     : https://prove2.me/theorems/b37e876c-f8fa-563d-83a3-011e9f99502c
-- title:
--   Gap: fit gap
-- statement:
--   The Gap construction uses the fit gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/GapArith.lean#L293-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/GapArith.lean#L293-L310

import Mathlib
import Definitions.hex_c0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelModelsOfFunctoriality
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_7d.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_GapArith
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open Formalism.IndefR.Mult IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.Gap

theorem UpperTheory.Lit.Bur.Gap.fit_gap {D : D7} (large₂ : SizeData₂ D) (hs : SizeRows large₂) {T : Type} {L : LevCh D T} {μ0 : T} (hL : L.Is μ0) {sc : Consts}
    (hsc : sc.cGap = 1) (G : GridData L sc) (MB : DSModel (G.V (.grid D.R.m 0)) (GlobalTheory.SepRows.parRow D sc.cGap D.R.m))
    (τ : D.what₂.Tau) :
    Formalism.QuantumDeterminants.IsHCParam (MB.lam τ) ∧ ∃ h : ℝ, 120 * ((G.V (.grid D.R.m 0)).rank : ℝ) ^ 3 ≤ h ∧
      Formalism.QuantumDeterminants.GapAtLeast (MB.ε τ) (MB.lam τ) h := by sorry
