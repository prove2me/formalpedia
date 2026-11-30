-- Prove2me | Theorems.hex_8a.hex_09.Thm_UpperTheory_V_AlgebraTools_IsCplAt_dvr
-- name    : UpperTheory.V.AlgebraTools.IsCplAt.dvr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:06.272878+00:00
-- url     : https://prove2.me/theorems/8a09d074-bb20-5254-b5b9-f71783b4d3cc
-- title:
--   Is Cpl At: dvr
-- statement:
--   The Is Cpl At construction uses the dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplDvr.lean#L9-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplDvr.lean#L9-L87

import Mathlib
import Definitions.hex_95.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IsCplAtSelf
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_54.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplReg
import Definitions.hex_30.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplMap
import Definitions.hex_8b.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.IsCplAt.dvr :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (π : R), Prime π →
      ∀ (B : Type) [CommRing B] [IsLocalRing B] [Algebra R B], IsCplAt R (Ideal.span {π}) B →
      ∃ _ : IsDomain B, IsDiscreteValuationRing B ∧ Irreducible (algebraMap R B π) := by sorry
