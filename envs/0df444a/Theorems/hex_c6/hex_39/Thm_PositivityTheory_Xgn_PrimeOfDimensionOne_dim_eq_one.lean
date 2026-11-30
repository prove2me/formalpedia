-- Prove2me | Theorems.hex_c6.hex_39.Thm_PositivityTheory_Xgn_PrimeOfDimensionOne_dim_eq_one
-- name    : PositivityTheory.Xgn.PrimeOfDimensionOne.dim_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:38:23.304117+00:00
-- url     : https://prove2.me/theorems/c63985d3-a364-564f-a1f1-8e3d9ff26219
-- title:
--   Prime Of Dimension One: dim eq one
-- statement:
--   The Prime Of Dimension One construction uses the dim eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsPrimeDimOneAvoiding.lean#L7-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsPrimeDimOneAvoiding.lean#L7-L49

import Mathlib
import Definitions.hex_1d.hex_e0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPrimeDimOneAvoiding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.PrimeOfDimensionOne
open IsLocalRing

theorem PositivityTheory.Xgn.PrimeOfDimensionOne.dim_eq_one (B : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsLocalRing B]
    (f : B) (hf : f ≠ 0) (hm : f ∈ maximalIdeal B)
    (h : ∀ Q : Ideal B, Q.IsPrime → Q ≠ ⊥ → f ∈ Q) : ringKrullDim B = 1 := by sorry
