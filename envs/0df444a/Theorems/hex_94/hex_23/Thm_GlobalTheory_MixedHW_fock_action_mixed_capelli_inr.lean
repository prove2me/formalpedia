-- Prove2me | Theorems.hex_94.hex_23.Thm_GlobalTheory_MixedHW_fock_action_mixed_capelli_inr
-- name    : GlobalTheory.MixedHW.fock_action_mixed_capelli_inr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:17:14.11592+00:00
-- url     : https://prove2.me/theorems/942368f4-9ada-5ef1-abef-e1a85368ade9
-- title:
--   Mixed HW: fock action mixed capelli inr
-- statement:
--   The Mixed HW construction uses the fock action mixed capelli inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L26-L40

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_d7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliHighestWeightVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CompactHarm
open GlobalTheory GlobalTheory.MixedHW
variable {P Q R S : ℕ}

theorem GlobalTheory.MixedHW.fock_action_mixed_capelli_inr (a b : Fin Q) (f : Pol P Q R S) :
    fockAct1 P Q R S (Eab (.inr a) (.inr b)) f =
      -GlobalTheory.Capelli.mixedOp ℂ (GlobalTheory.LowIrr.zR P Q R S) (GlobalTheory.LowIrr.yS P Q R S)
        (finSumFinEquiv (.inr b)) (finSumFinEquiv (.inr a)) f -
      (if a = b then ((cPair R S : ℚ) : ℂ) else 0) • f := by sorry
