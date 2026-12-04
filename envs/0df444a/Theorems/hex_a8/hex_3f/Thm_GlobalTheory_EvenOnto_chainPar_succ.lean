-- Prove2me | Theorems.hex_a8.hex_3f.Thm_GlobalTheory_EvenOnto_chainPar_succ
-- name    : GlobalTheory.EvenOnto.chainPar_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:23:20.17022+00:00
-- url     : https://prove2.me/theorems/a83f8617-a504-534f-8a64-1b252a1f5227
-- title:
--   Even Onto: chain Par succ
-- statement:
--   The Even Onto construction uses the chain Par succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ChainParSucc.lean#L221-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ChainParSucc.lean#L221-L222

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_16.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ChainParSucc
import Theorems.hex_ce.hex_9b.Thm_GlobalTheory_ChainOnto_chainPar_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.Chain (IsVacVec ptOf signed)
open GlobalTheory.ChainOnto (stepPar)
open GlobalTheory GlobalTheory.EvenOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {c : Com D} {s s' : PiLocalization₂ D}

theorem GlobalTheory.EvenOnto.chainPar_succ (c : Com D) (B : GlobalTheory.LFun.Fam D.host.E) (k : ℕ) :
    chainPar c B (k + 1) = stepPar (c.χ k) (c.χ k) c.t (chainPar c B k) := by sorry
