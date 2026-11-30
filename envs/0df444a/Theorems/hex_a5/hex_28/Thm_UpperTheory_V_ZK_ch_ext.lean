-- Prove2me | Theorems.hex_a5.hex_28.Thm_UpperTheory_V_ZK_ch_ext
-- name    : UpperTheory.V.ZK.ch_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:30:37.339637+00:00
-- url     : https://prove2.me/theorems/a528fe4a-2856-5623-9d70-77194d7438fa
-- title:
--   ZK: ch ext
-- statement:
--   The ZK construction uses the ch ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L31-L34

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}

theorem UpperTheory.V.ZK.ch_ext {n : ℕ} {M : Type} [AddCommGroup M] [Module A M] {f g : Ch A G n →ₗ[A] M}
    (h : ∀ x, f (Finsupp.single x 1) = g (Finsupp.single x 1)) (z : Ch A G n) : f z = g z := by sorry
