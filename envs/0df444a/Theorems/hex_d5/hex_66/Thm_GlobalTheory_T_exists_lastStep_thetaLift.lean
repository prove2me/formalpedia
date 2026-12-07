-- Prove2me | Theorems.hex_d5.hex_66.Thm_GlobalTheory_T_exists_lastStep_thetaLift
-- name    : GlobalTheory.T.exists_lastStep_thetaLift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:11:21.074502+00:00
-- url     : https://prove2.me/theorems/d5661d76-0c6e-5ef3-be41-b7d5058e018d
-- title:
--   T: exists last Step theta Lift
-- statement:
--   The T construction uses the exists last Step theta Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLastStepThetaLiftStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLastStepThetaLiftStatement.lean#L8-L9

import Mathlib
import Definitions.hex_af.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLastStepThetaLift
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_d6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLastStepThetaLiftStatement
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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

theorem GlobalTheory.T.exists_lastStep_thetaLift : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.IsFam → R.IsModels → R.IsChainW → R.ex_ioX := by sorry
