-- Prove2me | Theorems.hex_4c.hex_05.Thm_GlobalTheory_WpFam_isFam_wp_wpd
-- name    : GlobalTheory.WpFam.isFam_wp_wpd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:44:14.465886+00:00
-- url     : https://prove2.me/theorems/4c059b8e-fff6-5df6-ad64-9001b8ccad06
-- title:
--   Wp Fam: is Fam wp wpd
-- statement:
--   The Wp Fam construction uses the is Fam wp wpd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeierstrassPTorsionIsModularFamily.lean#L107-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeierstrassPTorsionIsModularFamily.lean#L107-L139

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_2e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneityOfIsTauOfStatement
import Definitions.hex_d9.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTauOfUpperHalfPlaneLatticeSmulSL2Z
import Definitions.hex_ac.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassPTorsionIsModularFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open GlobalTheory.QFam GlobalTheory.WpFam
open GlobalTheory GlobalTheory.WpFam
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate

theorem GlobalTheory.WpFam.isFam_wp_wpd : ∀ (N : ℕ) [NeZero N],
    _root_.GlobalTheory.QFam.IsFam (_root_.GlobalTheory.WpFam.vact N) 2
        (_root_.GlobalTheory.WpFam.wp N) ∧
      _root_.GlobalTheory.QFam.IsFam (_root_.GlobalTheory.WpFam.vact N) 3
        (_root_.GlobalTheory.WpFam.wpd N) := by sorry
