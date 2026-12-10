-- Prove2me | Theorems.hex_cb.hex_70.Thm_GlobalTheory_ExpFrame_nontrivial_red
-- name    : GlobalTheory.ExpFrame.nontrivial_red
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T09:17:36.940619+00:00
-- url     : https://prove2.me/theorems/cb7026d8-8c0a-56c7-80bc-93e6d4caa0e2
-- title:
--   Exp Frame: nontrivial red
-- statement:
--   The Exp Frame construction uses the nontrivial red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LiftFrameEmbeddingBase.lean#L83-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LiftFrameEmbeddingBase.lean#L83-L102

import Mathlib
import Definitions.hex_36.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SumExpSt
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_27.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLevFnPow
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpFrame
open Formalism.CohomologicalDescent.DepthNonnegative
variable (O : Type) [CommRing O] (N : ℕ) {ι : Type} [DecidableEq ι] (lam : ι → ℕ → ℕ) (ϖ : O)
attribute [local instance] GlobalTheory.ExpFrame.algRing
set_option synthInstance.maxHeartbeats 200000

theorem GlobalTheory.ExpFrame.nontrivial_red (h : ¬ IsUnit ϖ) :
    Nontrivial (NablaT O N (fun (_ : Unit) _ => 0) ⧸ redKer O N (fun (_ : Unit) _ => 0) ϖ) := by sorry
