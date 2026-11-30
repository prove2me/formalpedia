-- Prove2me | Theorems.hex_ca.hex_6d.Thm_GlobalTheory_PDA_Model_not_isLev
-- name    : GlobalTheory.PDA.Model.not_isLev
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:56:27.528545+00:00
-- url     : https://prove2.me/theorems/ca6da53f-7cd6-5ff7-a9e2-7137c2d89a73
-- title:
--   Model: not is Lev
-- statement:
--   The Model construction uses the not is Lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/LevelCriteria/IsLevOneIff.lean#L134-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/LevelCriteria/IsLevOneIff.lean#L134-L140

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Theorems.hex_dc.hex_45.Thm_GlobalTheory_PDA_PDPoly_IsStd_not_isLev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers Polynomial TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}

theorem GlobalTheory.PDA.Model.not_isLev [Nontrivial B] (Q : PDPoly B) (δ : DividedPowers J) (η : DividedPowers (Q.ext J))
    (h : Q.IsStd δ η) (N : ℕ) : ¬ IsLev η N := by sorry
