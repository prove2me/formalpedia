-- Prove2me | Theorems.hex_64.hex_f2.Thm_UpperTheory_V_AlgebraTools_isCplAt_cplAt
-- name    : UpperTheory.V.AlgebraTools.isCplAt_cplAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:28:44.479583+00:00
-- url     : https://prove2.me/theorems/64f26fe9-8e3b-5a54-9056-49513ad69d52
-- title:
--   Algebra Tools: is Cpl At cpl At
-- statement:
--   The Algebra Tools construction uses the is Cpl At cpl At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplEx.lean#L33-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplEx.lean#L33-L68

import Mathlib
import Definitions.hex_95.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IsCplAtSelf
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNoetherianRingAdicCompletionOfNoetherian
import Definitions.hex_09.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.isCplAt_cplAt :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (p : Ideal R) [p.IsPrime], IsCplAt R p (CplAt R p) := by sorry
