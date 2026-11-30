-- Prove2me | Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
-- name    : UpperTheory.V.ZK.cone_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:30:32.91793+00:00
-- url     : https://prove2.me/theorems/b9191571-5556-59a0-970f-f1dea01d53cf
-- title:
--   ZK: cone single
-- statement:
--   The ZK construction uses the cone single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L23-L25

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

theorem UpperTheory.V.ZK.cone_single (a : G) (n : ℕ) (x : Fin n → G) (c : A) :
    cone A a n (Finsupp.single x c) = Finsupp.single (Fin.cons a x : Fin (n + 1) → G) c := by sorry
