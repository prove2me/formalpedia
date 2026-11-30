-- Prove2me | Theorems.hex_bd.hex_8b.Thm_PositivityTheory_Xgn_MonogenicSeparating_ex_unif
-- name    : PositivityTheory.Xgn.MonogenicSeparating.ex_unif
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:38:15.562134+00:00
-- url     : https://prove2.me/theorems/bd8b589d-41a4-53f9-a480-8b124f77bf1c
-- title:
--   Monogenic Separating: ex unif
-- statement:
--   The Monogenic Separating construction uses the ex unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsMonogenicSeparating.lean#L73-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsMonogenicSeparating.lean#L73-L100

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsMonogenicSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct

theorem PositivityTheory.Xgn.MonogenicSeparating.ex_unif (E : Type) [Field E] [NumberField E] (P : Ideal (𝓞 E)) (hP : P.IsPrime) :
    ∃ π ∈ P, ∀ b ∈ P, ∃ t, t ∉ P ∧ π ∣ t * b := by sorry
