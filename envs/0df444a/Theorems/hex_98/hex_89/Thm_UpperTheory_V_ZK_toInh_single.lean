-- Prove2me | Theorems.hex_98.hex_89.Thm_UpperTheory_V_ZK_toInh_single
-- name    : UpperTheory.V.ZK.toInh_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:30:30.798718+00:00
-- url     : https://prove2.me/theorems/98897ef6-9f48-5f93-ad34-dcf2acb89caa
-- title:
--   ZK: to Inh single
-- statement:
--   The ZK construction uses the to Inh single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L136-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L136-L138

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
variable [Group G]

theorem UpperTheory.V.ZK.toInh_single (n : ℕ) (x : Fin (n + 1) → G) (c : A) :
    toInh A G n (Finsupp.single x c) = Finsupp.single (fun i => (x i.castSucc)⁻¹ * x i.succ) c := by sorry
