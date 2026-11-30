-- Prove2me | Theorems.hex_d4.hex_95.Thm_ThreeSum_WeightedKernel_product_meets
-- name    : ThreeSum.WeightedKernel.product_meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:53:45.938655+00:00
-- url     : https://prove2.me/theorems/d4955660-f4cd-4cb9-971a-7619c4825636
-- title:
--   Weighted Kernel: product meets
-- statement:
--   The Weighted Kernel construction uses the product meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/KernelProgram.lean#L186-L194
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/KernelProgram.lean#L186-L194

import Definitions.hex_9a.hex_b0.Def_Submission_Weighted_NearSourceWords
import Definitions.hex_ed.hex_2e.Def_Submission_Weighted_BankStages
import Definitions.hex_26.hex_3d.Def_Submission_Weighted_BankCanonical
import Definitions.hex_03.hex_b8.Def_Submission_Weighted_LightEnumeration
import Definitions.hex_85.hex_80.Def_Submission_Weighted_LightNearEnumerationMain
import Definitions.hex_60.hex_88.Def_Submission_Weighted_FrozenPhysical
import Definitions.hex_a1.hex_b0.Def_Submission_Weighted_NearSetup
import Definitions.hex_29.hex_b5.Def_Submission_Weighted_KernelProgram
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedKernel
open Light ThreeSum.LightSubsetAddress
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryEuler
open ThreeSum.WeightedBankEnumeration (cacheCost)
open ThreeSum.TernaryCodeSemantics ThreeSum.WeightedPhysicalEuler
open ThreeSum.WeightedBankStageModel ThreeSum.TernaryFrozenQueryStages
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {lim : Limits}

theorem ThreeSum.WeightedKernel.product_meets {d a b dst n U V : ℕ}
    (μ : ℕ→ℤ) (hw : (lim.space : ℤ)≤lim.word)
    (ha : a+n≤lim.space) (hb : b+n≤lim.space) (hdst : dst+n≤lim.space)
    (hsepA : LightArray.SourceSafe a dst n) (hsepB : LightArray.SourceSafe b dst n)
    (hA : ∀ j<n, |μ (a+j)|≤U) (hB : ∀ j<n, |μ (b+j)|≤V)
    (hword : (U : ℤ)*(V : ℤ)≤lim.word) :
    Meets lim program 35 d [a,b,dst,n] μ (LightTernaryProduct.time n)
      (fun _ ν => (∀ j<n, ν (dst+j)=μ (a+j)*μ (b+j)) ∧ SameOutside μ ν dst n) := by sorry
