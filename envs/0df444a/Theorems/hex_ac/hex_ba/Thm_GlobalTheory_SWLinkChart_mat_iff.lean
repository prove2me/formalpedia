-- Prove2me | Theorems.hex_ac.hex_ba.Thm_GlobalTheory_SWLinkChart_mat_iff
-- name    : GlobalTheory.SWLinkChart.mat_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:19:15.373255+00:00
-- url     : https://prove2.me/theorems/acba9b14-dbf7-5939-a8f3-bc5eabe631a4
-- title:
--   SWLink Chart: mat iff
-- statement:
--   The SWLink Chart construction uses the mat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittChangeBasisUnitaryIso.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittChangeBasisUnitaryIso.lean#L66-L70

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_34.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittChangeBasisUnitaryIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
open GlobalTheory GlobalTheory.SWLinkChart

theorem GlobalTheory.SWLinkChart.mat_iff {D : D7} {k : ℕ} (g S S' J W : Mx D k k) (h1 : S * S' = 1) (hG : Sᵀ * J * cj S = W) (hW : cj W = W) :
    gᵀ * J * cj g = J ↔ adj (S' * g * S) * W * (S' * g * S) = W := by sorry
