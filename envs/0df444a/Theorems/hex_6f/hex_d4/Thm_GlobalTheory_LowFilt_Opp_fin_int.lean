-- Prove2me | Theorems.hex_6f.hex_d4.Thm_GlobalTheory_LowFilt_Opp_fin_int
-- name    : GlobalTheory.LowFilt.Opp.fin_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:09:10.075439+00:00
-- url     : https://prove2.me/theorems/6fd40e41-7fe0-5da1-ac1d-f227898569cb
-- title:
--   Opp: fin int
-- statement:
--   The Opp construction uses the fin int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOppositeIsotropicPair.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOppositeIsotropicPair.lean#L30-L32

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOppositeIsotropicPair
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

theorem GlobalTheory.LowFilt.Opp.fin_int (D : Datum H) : Module.Finite ℤ D.La := by sorry
