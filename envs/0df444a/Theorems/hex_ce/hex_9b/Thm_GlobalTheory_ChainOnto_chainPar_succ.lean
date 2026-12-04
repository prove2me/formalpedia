-- Prove2me | Theorems.hex_ce.hex_9b.Thm_GlobalTheory_ChainOnto_chainPar_succ
-- name    : GlobalTheory.ChainOnto.chainPar_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:14:40.953888+00:00
-- url     : https://prove2.me/theorems/ce9b353c-822e-569c-bb12-4b2ccf320ac7
-- title:
--   Chain Onto: chain Par succ
-- statement:
--   The Chain Onto construction uses the chain Par succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChainParSucc.lean#L229-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChainParSucc.lean#L229-L230

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaSourceAction
import Definitions.hex_e5.hex_39.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalVolumeLift
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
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
open GlobalTheory GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {c : Com D} {s s' : PiLocalization₂ D}

theorem GlobalTheory.ChainOnto.chainPar_succ (c : Com D) (B : GlobalTheory.LFun.Fam D.host.E) (k : ℕ) :
    chainPar c B (k + 1) = stepPar (c.chS (k + 1)) (c.chT (k + 1)) D.R.t (chainPar c B k) := by sorry
