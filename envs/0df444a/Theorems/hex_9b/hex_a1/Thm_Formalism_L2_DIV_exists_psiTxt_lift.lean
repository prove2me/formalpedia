-- Prove2me | Theorems.hex_9b.hex_a1.Thm_Formalism_L2_DIV_exists_psiTxt_lift
-- name    : Formalism.L2.DIV.exists_psiTxt_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:03:57.433179+00:00
-- url     : https://prove2.me/theorems/9ba1f668-7dac-583e-b7e9-b705a8307dc0
-- title:
--   DIV: exists psi Txt lift
-- statement:
--   The DIV construction uses the exists psi Txt lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L84-L95

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
variable (D : Formalism.BasicNotions.D7)

theorem Formalism.L2.DIV.exists_psiTxt_lift {PP : Pl D.host.E} {n : ℕ} [NeZero n] (res : kP PP ≃+* ZMod n) {ζ : D.what₂.LL} (hζ : ζ ^ n = 1)
    (he : D.what₂.embLL ζ = Complex.exp (2 * Real.pi * Complex.I / n)) :
    ∃ χ : AddChar (kP PP) D.what₂.LL, ∀ c, D.what₂.embLL (χ c) = psiTxt D res c := by sorry
