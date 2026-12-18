-- Prove2me | Theorems.hex_ad.hex_eb.Thm_GlobalTheory_LowFilt_datum_finite_int
-- name    : GlobalTheory.LowFilt.datum_finite_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:27:07.972722+00:00
-- url     : https://prove2.me/theorems/adeb8f14-0236-5094-91b2-9df8431be43f
-- title:
--   Low Filt: datum finite int
-- statement:
--   The Low Filt construction uses the datum finite int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveModOfSurjectiveModOpposite.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveModOfSurjectiveModOpposite.lean#L13-L15

import Mathlib
import Definitions.hex_46.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfIsometryApply
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntEqFinrankRingOfIntegersMul
import Definitions.hex_aa.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveModOfSurjectiveModOpposite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
noncomputable section
open GlobalTheory GlobalTheory.LowFilt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LowFilt.datum_finite_int (D : Datum H) : Module.Finite ℤ D.La := by sorry
