-- Prove2me | Theorems.hex_be.hex_8b.Thm_UpperTheory_V_AlgebraTools_Cx_Hom_H_comp
-- name    : UpperTheory.V.AlgebraTools.Cx.Hom.H_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:10.439237+00:00
-- url     : https://prove2.me/theorems/be8b0fd8-6539-4864-a169-61d1f51bdd39
-- title:
--   Hom: H comp
-- statement:
--   The Hom construction uses the H comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ContinuousContractNth.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ContinuousContractNth.lean#L82-L84

import Mathlib
import Definitions.hex_b9.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ContinuousContractNth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
attribute [instance] Cx.grp Cx.mod
open UpperTheory.V.AlgebraTools.Cx
variable {A : Type} [CommRing A]
open UpperTheory.V.AlgebraTools.Cx.Hom
variable {K L N : Cx A}

theorem UpperTheory.V.AlgebraTools.Cx.Hom.H_comp (ψ : Hom L N) (φ : Hom K L) (n : ℕ) (x : K.H n) :
    (ψ.comp φ).H n x = ψ.H n (φ.H n x) := by sorry
