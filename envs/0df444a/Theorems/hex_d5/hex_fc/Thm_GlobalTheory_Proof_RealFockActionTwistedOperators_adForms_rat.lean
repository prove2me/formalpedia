-- Prove2me | Theorems.hex_d5.hex_fc.Thm_GlobalTheory_Proof_RealFockActionTwistedOperators_adForms_rat
-- name    : GlobalTheory.Proof.RealFockActionTwistedOperators.adForms_rat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:40:14.224389+00:00
-- url     : https://prove2.me/theorems/d5fc4ae0-4332-547e-b760-0df6a76d8877
-- title:
--   Real Fock Action Twisted Operators: ad Forms rat
-- statement:
--   The Real Fock Action Twisted Operators construction uses the ad Forms rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealFockAction.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealFockAction.lean#L30-L34

import Mathlib
import Definitions.hex_82.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealActionRational
import Definitions.hex_12.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealFockAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.RealFockActionTwistedOperators
open GlobalTheory.IndefiniteRowSideFullHecke.RealActionRational

theorem GlobalTheory.Proof.RealFockActionTwistedOperators.adForms_rat {G Γ W : Type} [Group G] [Group Γ] (ι : Γ →* G) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ} {f : G → W} (hf : f ∈ Bridge.AdForms ι ρ J χ)
    (γ : Γ) (h : G) : f (ι γ * h) = ρ γ (f h) := by sorry
