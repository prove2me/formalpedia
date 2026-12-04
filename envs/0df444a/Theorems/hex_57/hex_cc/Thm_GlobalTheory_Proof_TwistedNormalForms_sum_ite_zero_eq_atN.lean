-- Prove2me | Theorems.hex_57.hex_cc.Thm_GlobalTheory_Proof_TwistedNormalForms_sum_ite_zero_eq_atN
-- name    : GlobalTheory.Proof.TwistedNormalForms.sum_ite_zero_eq_atN
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:53:10.797746+00:00
-- url     : https://prove2.me/theorems/57ccd3d0-3956-57a4-8574-5d2b1b95c4e7
-- title:
--   Twisted Normal Forms: sum ite zero eq at N
-- statement:
--   The Twisted Normal Forms construction uses the sum ite zero eq at N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedNormalForms.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedNormalForms.lean#L18-L28

import Mathlib
import Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IdxMatNF
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_b5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ToLinNfMatEqSumNfGen
import Definitions.hex_7d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeSandwichOfLatticeNormalForm
import Definitions.hex_72.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedNormalForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.TwistedNormalForms
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm GlobalTheory.QNormal
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.Proof.TwistedNormalForms.sum_ite_zero_eq_atN {n c : ℕ} (y : Fin (n + c) → E) :
    ∑ i : Fin c, (if i.1 = 0 then y (Fin.natAdd n i) else 0) = Loc.atN y n := by sorry
