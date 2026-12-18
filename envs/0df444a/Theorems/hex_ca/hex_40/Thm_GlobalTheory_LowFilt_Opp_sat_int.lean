-- Prove2me | Theorems.hex_ca.hex_40.Thm_GlobalTheory_LowFilt_Opp_sat_int
-- name    : GlobalTheory.LowFilt.Opp.sat_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:11:36.414533+00:00
-- url     : https://prove2.me/theorems/ca409646-dd6f-506c-b33d-6e7854714e5d
-- title:
--   Opp: sat int
-- statement:
--   The Opp construction uses the sat int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOppositeIsotropicPair.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOppositeIsotropicPair.lean#L36-L41

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOppositeIsotropicPair
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.LowFilt GlobalTheory.LowFilt.Opp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {Z : Submodule (𝓞 E) D.La}

theorem GlobalTheory.LowFilt.Opp.sat_int (hZ : IsIsoSat D Z) (n : ℤ) (hn : n ≠ 0) (y : D.La) (hy : n • y ∈ Z) : y ∈ Z := by sorry
