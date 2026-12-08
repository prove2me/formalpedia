-- Prove2me | Theorems.hex_6f.hex_a7.Thm_GlobalTheory_SWLagTerms_LagrangianFrames_unitary_of_mt
-- name    : GlobalTheory.SWLagTerms.LagrangianFrames.unitary_of_mt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:09:13.072733+00:00
-- url     : https://prove2.me/theorems/6fa73277-dac8-5aa7-9d06-de1d5b361ea5
-- title:
--   Lagrangian Frames: unitary of mt
-- statement:
--   The Lagrangian Frames construction uses the unitary of mt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDoubledLagrangianOfRationalUnitaryFrame.lean#L118-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDoubledLagrangianOfRationalUnitaryFrame.lean#L118-L131

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
import Definitions.hex_81.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDoubledLagrangianOfRationalUnitaryFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory.RawLift GlobalTheory.SWLagTerms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SWLagTerms GlobalTheory.SWLagTerms.LagrangianFrames
variable {D : D7}

theorem GlobalTheory.SWLagTerms.LagrangianFrames.unitary_of_mt (W : HSp D) (γ : GA D (GlobalTheory.Doubling.dblSp W))
    (g₀ : Matrix (Fin (W.rank + W.rank)) (Fin (W.rank + W.rank)) D.host.E)
    (h : Formalism.L2.Theta.mt (GlobalTheory.Doubling.dblSp W) γ = g₀.map (incA D)) :
    g₀ᴴ * (GlobalTheory.Doubling.dblSp W).gram * g₀ = (GlobalTheory.Doubling.dblSp W).gram := by sorry
