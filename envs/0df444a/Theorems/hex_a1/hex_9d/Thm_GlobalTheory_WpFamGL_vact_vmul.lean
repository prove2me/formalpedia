-- Prove2me | Theorems.hex_a1.hex_9d.Thm_GlobalTheory_WpFamGL_vact_vmul
-- name    : GlobalTheory.WpFamGL.vact_vmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:23:52.057424+00:00
-- url     : https://prove2.me/theorems/a19df7ea-786b-5bc6-ad0f-7c6ddbd6b2a6
-- title:
--   Wp Fam GL: vact vmul
-- statement:
--   The Wp Fam GL construction uses the vact vmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VactVmul.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VactVmul.lean#L10-L16

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassPTorsionIsModularFamilyStatement
import Definitions.hex_26.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VactVmul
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
open GlobalTheory GlobalTheory.WpFamGL

theorem GlobalTheory.WpFamGL.vact_vmul (N : ℕ) (D α : GL (Fin 2) (ZMod N)) (e : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    vact N (vmul e (α * D)) γ = vmul e (gact N D α γ * D) := by sorry
