-- Prove2me | Theorems.hex_af.hex_81.Thm_GlobalTheory_StepLeft_valuation_det_stepLin_embX
-- name    : GlobalTheory.StepLeft.valuation_det_stepLin_embX
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:57:39.187706+00:00
-- url     : https://prove2.me/theorems/af8179f0-cb60-59b3-a9e5-60cf3ad64953
-- title:
--   Step Left: valuation det step Lin emb X
-- statement:
--   The Step Left construction uses the valuation det step Lin emb X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValuationDetStageVariablesEmbedGLEqOne.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValuationDetStageVariablesEmbedGLEqOne.lean#L36-L45

import Mathlib
import Definitions.hex_e9.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepLin
import Definitions.hex_bc.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationDetStageVariablesEmbedGLEqOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv GlobalTheory.StepLeft Classical
noncomputable section
open GlobalTheory GlobalTheory.StepLeft

theorem GlobalTheory.StepLeft.valuation_det_stepLin_embX : ∀ {k : Type} [Field k] [ValuativeRel k] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ} (κ : GL n k), valuation k (gdet κ : k) = 1 → valuation k (stepLin n' (embX c κ).val).det = 1 := by sorry
