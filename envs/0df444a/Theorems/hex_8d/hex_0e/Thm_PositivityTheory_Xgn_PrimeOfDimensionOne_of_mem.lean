-- Prove2me | Theorems.hex_8d.hex_0e.Thm_PositivityTheory_Xgn_PrimeOfDimensionOne_of_mem
-- name    : PositivityTheory.Xgn.PrimeOfDimensionOne.of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:38:46.787595+00:00
-- url     : https://prove2.me/theorems/8d0eed69-370d-49e4-bf3b-dd21c167d859
-- title:
--   Prime Of Dimension One: of mem
-- statement:
--   The Prime Of Dimension One construction uses the of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsPrimeDimOneAvoiding.lean#L51-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsPrimeDimOneAvoiding.lean#L51-L81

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

theorem PositivityTheory.Xgn.PrimeOfDimensionOne.of_mem (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    (f : A) (hf : f ≠ 0) (hm : f ∈ maximalIdeal A) :
    ∃ P : Ideal A, P.IsPrime ∧ f ∉ P ∧ ringKrullDim (A ⧸ P) = 1 := by sorry
