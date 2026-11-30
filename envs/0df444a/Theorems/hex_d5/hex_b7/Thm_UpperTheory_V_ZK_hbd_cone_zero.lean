-- Prove2me | Theorems.hex_d5.hex_b7.Thm_UpperTheory_V_ZK_hbd_cone_zero
-- name    : UpperTheory.V.ZK.hbd_cone_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:30:32.410377+00:00
-- url     : https://prove2.me/theorems/d5b76ec1-e666-5534-8777-c03de4a72458
-- title:
--   ZK: hbd cone zero
-- statement:
--   The ZK construction uses the hbd cone zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L51-L56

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

theorem UpperTheory.V.ZK.hbd_cone_zero (a : G) (y : Ch A G 0) : hbd A G 0 (cone A a 0 y) = y := by sorry
