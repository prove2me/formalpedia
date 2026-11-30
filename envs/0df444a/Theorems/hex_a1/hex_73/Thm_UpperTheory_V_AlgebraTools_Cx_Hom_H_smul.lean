-- Prove2me | Theorems.hex_a1.hex_73.Thm_UpperTheory_V_AlgebraTools_Cx_Hom_H_smul
-- name    : UpperTheory.V.AlgebraTools.Cx.Hom.H_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:01.613428+00:00
-- url     : https://prove2.me/theorems/a1739bbf-4c29-5fa5-bb6b-67bd1f1e2414
-- title:
--   Hom: H smul
-- statement:
--   The Hom construction uses the H smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ContinuousContractNth.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ContinuousContractNth.lean#L89-L90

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

theorem UpperTheory.V.AlgebraTools.Cx.Hom.H_smul (a : A) (φ : Hom K L) (n : ℕ) (x : K.H n) : (φ.smul a).H n x = a • φ.H n x := by sorry
