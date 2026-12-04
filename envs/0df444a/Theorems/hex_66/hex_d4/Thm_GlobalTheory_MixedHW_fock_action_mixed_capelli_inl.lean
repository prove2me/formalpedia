-- Prove2me | Theorems.hex_66.hex_d4.Thm_GlobalTheory_MixedHW_fock_action_mixed_capelli_inl
-- name    : GlobalTheory.MixedHW.fock_action_mixed_capelli_inl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:17:24.317486+00:00
-- url     : https://prove2.me/theorems/66d420f5-a0a4-50c3-8926-8e7b0c43d3f7
-- title:
--   Mixed HW: fock action mixed capelli inl
-- statement:
--   The Mixed HW construction uses the fock action mixed capelli inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L10-L24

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

theorem GlobalTheory.MixedHW.fock_action_mixed_capelli_inl (a b : Fin P) (f : Pol P Q R S) :
    fockAct1 P Q R S (Eab (.inl a) (.inl b)) f =
      GlobalTheory.Capelli.mixedOp ℂ (GlobalTheory.LowIrr.zR P Q R S) (GlobalTheory.LowIrr.yS P Q R S)
        (finSumFinEquiv (.inl a)) (finSumFinEquiv (.inl b)) f +
      (if a = b then ((cPair R S : ℚ) : ℂ) else 0) • f := by sorry
