-- Prove2me | Theorems.hex_76.hex_fa.Thm_GlobalTheory_T_exists_lastStep_intertwiner_chain
-- name    : GlobalTheory.T.exists_lastStep_intertwiner_chain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:28:56.516918+00:00
-- url     : https://prove2.me/theorems/76fa7c31-7496-59ee-bfeb-ba0d55431b4e
-- title:
--   T: exists last Step intertwiner chain
-- statement:
--   The T construction uses the exists last Step intertwiner chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLastStepIntertwinerChainStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLastStepIntertwinerChainStatement.lean#L8-L9

import Mathlib
import Definitions.hex_01.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLastStepIntertwinerChain
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLastStepIntertwinerChainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_lastStep_intertwiner_chain : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.IsFam → R.IsModels → R.IsChainW → R.ex_ItX := by sorry
