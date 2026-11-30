-- Prove2me | Theorems.hex_74.hex_32.Thm_UpperTheory_V_ZK_toInh_partialProd
-- name    : UpperTheory.V.ZK.toInh_partialProd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:30:48.283132+00:00
-- url     : https://prove2.me/theorems/7432539e-6dc3-5733-a142-27588f8aec52
-- title:
--   ZK: to Inh partial Prod
-- statement:
--   The ZK construction uses the to Inh partial Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L140-L142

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

theorem UpperTheory.V.ZK.toInh_partialProd (n : ℕ) (g : Fin n → G) (c : A) :
    toInh A G n (Finsupp.single (Fin.partialProd g) c) = Finsupp.single g c := by sorry
