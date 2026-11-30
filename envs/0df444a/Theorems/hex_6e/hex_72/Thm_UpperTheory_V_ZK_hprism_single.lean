-- Prove2me | Theorems.hex_6e.hex_72.Thm_UpperTheory_V_ZK_hprism_single
-- name    : UpperTheory.V.ZK.hprism_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:30:37.320755+00:00
-- url     : https://prove2.me/theorems/6e72ae97-2467-5574-b3b4-1a89bd025931
-- title:
--   ZK: hprism single
-- statement:
--   The ZK construction uses the hprism single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L77-L79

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

theorem UpperTheory.V.ZK.hprism_single (f : G → G) (n : ℕ) (x : Fin n → G) (c : A) : hprism A f n (Finsupp.single x c) =
    c • ∑ i : Fin n, ((-1 : A) ^ (i : ℕ)) • Finsupp.single (pv f i x) 1 := by sorry
